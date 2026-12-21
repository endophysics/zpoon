#!/usr/bin/env python3
"""Run receipt-bearing mandatory qualification controls."""
from __future__ import annotations

import argparse
from contextlib import nullcontext
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import runpy
import signal
import subprocess
import sys
import time
from typing import Any, Callable

from observations import identity


class QualificationError(ValueError):
    pass


@dataclass
class PartialQualification:
    """Component-owned progress retained by the existing failed receipt."""

    cases: list[dict[str, Any]] = field(default_factory=list)
    artifacts: list[dict[str, Any]] = field(default_factory=list)
    report: Callable[[], dict[str, Any]] | None = None
    execution_accounting: dict[str, Any] | None = None


class ProcessInfrastructureError(QualificationError):
    """The supervised job cannot provide a qualification result."""


class ProcessDeadline(ProcessInfrastructureError):
    pass


class ProcessResourceLimit(ProcessInfrastructureError):
    pass


class ProcessSupervisionError(ProcessInfrastructureError):
    """The supervisor itself failed, not the job or its resource budget."""


CATALOG_TESTS = (
    "test_lean_header.py",
    "test_concrete_blake_build_artifacts.py",
    "test_sapling_sync_audit.py",
    "test_branch_reference.py",
    "mutation_module_closure_controls.py",
    "v7_module_units_controls.py",
    "test_seed_evidence.py",
    "test_seed_histories.py",
    "test_seed_distribution.py",
    "test_work_reference.py",
    "test_work_delivery.py",
    "test_work_qualification.py",
    "catalog_requirements.py",
    "catalog_views.py",
    "contract_integrity_regressions.py",
    "observation_controls.py",
    "blake2b256_evidence_controls.py",
    "source_package_regressions.py",
    "offline_config_regressions.py",
    "adversarial_controls.py",
    "review_capsule_controls.py",
    "utxo_provenance_inventory_controls.py",
    "test_ironwood_recovery.py",
    "test_ironwood_recovery_gate.py",
    "test_sapling_recovery.py",
    "test_sapling_recovery_gate.py",
    "test_sapling_recovery_transport.py",
    "test_sapling_recovery_native.py",
    "test_sapling_recovery_mutations.py",
    "test_sapling_recovery_source.py",
    "note_tree_trace_regressions.py",
    "test_script_sigops_reference.py",
    "test_script_vm_reference.py",
    "test_script_vm_capsule.py",
    "test_sapling_balance.py",
    "test_sapling_tree_reference.py",
    "test_sapling_tree_vectors.py",
    "test_sapling_tree_mutations.py",
    "sapling_tree_genuine.py",
)
MUTATION_CONTROLS = {
    "changed private implementation", "private unapproved axiom", "private compiler substitution",
    "forbidden private meta path", "missing facade re-export", "missing private companion",
    "omitted public equivalence",
    "coupled checker and predicate change",
    "extra acceptance premise",
    "admitted proof",
    "compiler substitution",
    "executable import from registered specification",
    "registered source predicate alias through acceptPrepared",
    "primitive-to-composed-validation through intermediate",
    "offline effective-policy drift",
    "modeled upgrade missing from projection",
    "unmapped Lean upgrade identity",
}

MANDATORY_CASES = {
    "test_work_qualification.py": {
        "test_invalid_target_cannot_score", "test_changed_coin_same_key", "test_equal_work_uses_first_leaf",
        "test_missing_eligible_candidate", "test_stale_ticket_retains_original",
    },
    "test_work_reference.py": {
        "test_compact_boundaries", "test_full_path_totals_and_order",
        "test_header_framing", "test_detached_exact_recheck",
    },
    "test_work_delivery.py": {
        "test_roundtrip_inventory_and_modes", "test_multiple_independently_hashed_parts",
        "test_external_inventory_must_match_distribution", "test_missing_sidecars_are_incomplete",
        "test_reject_substituted_index_or_archive", "test_reject_traversal_links_and_modes_even_if_outer_hash_updated",
        "test_reject_unexpected_binary_archive_and_symlink", "test_limit_is_actual_compressed_size_and_cleans_failure",
        "test_destination_must_be_new_and_outside_campaign",
    },
    "test_seed_distribution.py": {
        "test_pinned_source_restores_only_executable_marker",
        "test_changed_executable_rejected_by_source_checker",
        "test_missing_protocol_member_rejected_by_inventory",
        "test_same_size_protocol_substitution_rejected_by_digest",
        "test_replaced_source_manifest_rejected_by_pin",
        "test_upstream_rejects_unsafe_or_colliding_members",
    },
    "test_seed_evidence.py": {
        "test_missing_and_substituted_obligations_are_refused",
        "test_complete_module_groups_refuse_missing_and_extra_members",
        "test_resealed_audit_omission_is_refused",
    },
    "test_seed_histories.py": {
        "test_independent_fee_losses", "test_checkpoint_boundaries",
        "test_occurrence_association_refusals", "test_research_profile_identity",
        "test_inclusive_genesis_is_not_literal_configured_issuance",
    },
    "test_branch_reference.py": {
        "test_extensional_maps_and_duplicate_keys", "test_inverse_before_images_and_absent_vs_null",
        "test_association_and_malformed_edits_refuse_without_publication",
        "test_failed_switch_progress_never_publishes_and_recovers", "test_aba_and_records_from_same_height_other_fork",
        "test_seeded_supplied_controls", "test_non_mutating_forward_and_comparison",
    },
    "test_lean_header.py": {
        "test_compiler_modifiers_and_command_boundary", "test_keep_declaration_modifiers",
        "test_invalid_or_unsupported_header_blocks_experiment", "test_legacy_fixture_cannot_be_mistaken_for_module",
    },
    "test_concrete_blake_build_artifacts.py": {
        "test_role_coverage_and_no_raw_trace_in_group", "test_missing_and_substituted_companions",
        "test_detached_receipt_binds_roles_source_and_toolchain",
        "test_legacy_or_synthetic_build_cannot_replace_a_fresh_module", "test_foreign_module",
    },
    "test_sapling_sync_audit.py": {
        "test_source_built_archive_and_relocated_readback", "test_missing_companions",
        "test_wrong_source_toolchain_or_failed_build", "test_other_build_group_with_resealed_inventory",
        "test_foreign_audit_result_and_synthetic_trace",
    },
    "mutation_module_closure_controls.py": {
        "test_compiled_terminal_requires_all_roles",
        "test_companion_identity_and_foreign_link",
        "test_private_and_meta_edges_rebuild_consumers", "test_foreign_root_rejected",
        "test_embedded_profile_is_bound_to_compiled_closure",
        "test_substituted_or_missing_companions", "test_retained_role_substitution",
        "test_missing_retained_companion", "test_stale_invalidated_and_live_substitution",
        "test_unselected_live_sources_and_companions", "test_indirect_and_multiple_live_roots",
        "test_changed_source_cannot_add_foreign_import",
        "test_pristine_extra_rejected_before_copy",
        "test_retention_rejects_live_extras_and_partial_selections",
        "test_rebuilt_selection_and_source_only_terminal",
        "test_retention_rechecks_unrebuilt_roles_and_sources",
    },
    "v7_module_units_controls.py": {
        "test_header_and_sections_are_preserved", "test_missing_or_late_owner_is_not_imported_from_cache",
        "test_legacy_owner_is_not_a_module_experiment", "test_phase_only_local_dependency_is_rejected",
        "test_unclosed_namespace_rejected", "test_imported_or_omitted_equivalence_is_rejected",
    },
    "contract_integrity_regressions.py": {
        "test_compact_selection_preserves_semantics_and_independent_rows",
        "test_compact_selection_rejects_ambiguous_or_unbound_metadata",
        "test_compact_selection_authenticates_metadata_and_exact_import_edges",
        "test_definition_body_change_changes_transitive_semantic_digest",
        "test_extra_implicit_premise_changes_claim_statement",
        "test_rule_and_its_scenario_cannot_disappear_from_selected_contract",
        "test_real_forbidden_import_path_is_rejected",
        "test_registered_owner_is_checked_even_without_a_spec_suffix",
        "test_module_public_reachability_does_not_hide_private_meta_dependencies",
        "test_module_labels_and_public_metadata_cannot_be_omitted",
        "test_missing_private_theorem_body_is_incomplete",
        "test_source_header_disagrees_with_compiled_imports",
        "test_public_body_exposure_and_phase_are_contract_evidence",
        "test_scope_rejects_nonexistent_lean_operation_owner",
        "test_privileged_export_cannot_supply_a_hidden_or_meta_only_claim",
        "test_wrong_claim_premise_is_not_a_catalog_label_change",
        "test_role_cannot_relabel_an_endpoint_absent_from_the_elaborated_statement",
        "test_optional_configuration_inputs_are_bound_and_reported",
    },
    "fees_reference_controls.py": {
        "test_present_zero_bundle", "test_legacy_modes", "test_transport_boundaries", "test_funding_priority",
        "test_dropped_no_spends", "test_relaxed_nested_objects", "test_conflated_funding_stage",
        "test_transparent_sequence", "test_transparent_projection", "test_transparent_refusal_and_recovery",
    },
    "zip219_reference_controls.py": {
        "test_inventory_and_frozen_expectations", "test_context_and_priority",
        "test_source_and_decision_distinctions", "test_ordered_amount_and_full_coverage", "test_late_rejection",
    },
    "zip219_runner_controls.py": {
        "test_complete_evidence", "test_case_omissions_and_replacements", "test_repaired_source_substitutions",
        "test_guard_omissions", "test_mandatory_mutations", "test_ordinary_execution_binding",
        "test_wrong_proof_or_probe",
    },
    "v7_transparent_reference_controls.py": {
        "test_literal_absent_and_output", "test_literal_input_and_metadata", "test_literal_failures",
        "test_original_binding_and_composition", "test_pq_raw_and_local_checks",
        "test_serializer_and_strict_comparison", "test_prefix_is_outer_only_and_auth_order_is_visible",
        "test_inventory_is_ordered_and_frozen",
    },
    "v7_transparent_runner_controls.py": {
        "test_acquired_evidence", "test_inventory_substitution", "test_wrong_owner_or_status",
        "test_source_probe_or_receipt_substitution", "test_mutation_coverage_and_stage",
        "test_source_and_coupled_challenges",
    },
    "v7_shielded_reference_controls.py": {
        "test_literal_empty_and_reconstruction", "test_literal_failures_and_positive_companions",
        "test_source_identity_and_fields", "test_strict_comparator_and_owner_poison",
        "test_inventory_and_generated_distributions", "test_compact_boundaries_and_opaque",
        "test_expanded_nested_and_pair_controls", "test_encoding_uses_materialized_fields",
        "test_frozen_boundary_inventory", "test_proof_length_transition", "test_output_action_count_transition",
    },
    "v7_shielded_runner_controls.py": {
        "test_original_evidence", "test_missing_or_replaced_case", "test_missing_or_replaced_mutation",
        "test_stage_and_control_substitution", "test_changed_probe_or_audit", "test_role_and_owner_repair",
        "test_boundary_obligations",
        "test_local_proof_omission", "test_local_proof_binding",
    },
    "v7_reference_controls.py": {
        "test_inventory_and_comparator_poisons", "test_literal_empty_and_missing_final_count",
        "test_independent_bytes_writer_and_full_width", "test_weakened_reference_is_rejected",
        "test_stale_reference_pin_is_rejected", "test_substituted_observation_is_rejected",
        "test_request_substitution_is_rejected", "test_nested_payload_and_altered_prefix_boundaries",
        "test_literal_positions_and_budget_edges", "test_producer_cannot_erase_required_witnesses",
    },
    "v7_runner_controls.py": {
        "test_intact_handoff", "test_every_omission_and_singleton", "test_duplicate_and_substituted_faults",
        "test_wrong_witness_control_or_classification", "test_wrong_stage_and_missing_equivalences",
        "test_missing_or_unrelated_audit", "test_missing_build_or_downstream", "test_changed_probe",
        "test_changed_shared_dependency_or_contract", "test_inconsistent_tool_selections",
        "test_local_proof_omission", "test_local_proof_binding",
    },
    "sapling_provenance_evidence_controls.py": {
        "test_original_observations", "test_compact_correspondence", "test_page_protocol", "test_empty_and_carry",
        "test_failed_publication", "test_retry_and_successor", "test_installed_inventory", "test_parent_balance",
    },
    "sapling_tree_evidence_controls.py": {
        "test_unmodified_detached_inputs", "test_refusal_retries", "test_late_root_prefixes",
        "test_retry_after_preflight_does_not_skip_a_job", "test_wire_retry_job",
        "test_retry_message_and_child", "test_no_dependent_work_after_failure",
        "test_frozen_compression_nodes", "test_metadata_only_current_stage",
        "test_missing_and_foreign_authority", "test_payload_substitution_under_unchanged_jobs",
        "test_launch_omissions_and_substitutions",
    },
    "test_sapling_tree_reference.py": {
        "test_compression_boundaries", "test_independent_interval_order_and_batch",
        "test_reader_writer_distinction", "test_inventory_and_compression_controls",
        "test_schedule_rejects_relabelled_round", "test_supplied_capacity_and_empty_append",
    },
    "test_sapling_tree_vectors.py": {
        "test_fixed_vectors_accept_matching_queries", "test_distinct_canonical_substitutions_fail",
        "test_request_binding", "test_six_bit_level_and_high_child_bits",
    },
    "test_sapling_tree_mutations.py": {
        "test_launch_provenance_rejects_corruption", "test_exact_inventory_rejects_missing_and_equal_count_substitution",
        "test_frozen_parameter_expectations_distinguish_mutations", "test_resealed_unrelated_patch_is_rejected",
        "test_evidence_reader_rejects_changed_or_escaping_file",
    },
    "sapling_tree_genuine.py": {
        "test_exact_packing_and_source_context", "test_missing_and_foreign_reply", "test_same_root_wrong_frontier_control",
    },
    "blake2b256_evidence_controls.py": {
        "test_retained_results", "test_matching_wrong_answers", "test_consistent_campaign_forgery",
        "test_work_inventory", "test_malformed_rows", "test_answers_and_status", "test_host_authority",
    },
    "test_sapling_recovery.py": {
        "test_frozen_model_vector", "test_reencrypted_semantic_controls",
        "test_invalid_diversifier_after_decryption", "test_unsigned_and_wire_authentication",
        "test_non_prime_subgroup_point", "test_genuine_source_vector", "test_source_selection",
        "test_aead_exact_plaintext_sizes", "test_model_only_wrong_plaintext_widths",
    },
    "test_sapling_recovery_gate.py": {
        "test_evidence_substitution", "test_trace_association",
        "test_missing_source_response_and_private_artifacts",
        "test_untruthful_primitive", "test_missing_work", "test_exact_transport_inventory",
    },
    "test_sapling_recovery_transport.py": {
        "test_pinned_only_and_source_projection", "test_mismatch_and_wrong_scope_are_not_repaired",
        "test_fresh_trace_and_projection_are_authenticated",
    },
    "test_sapling_recovery_native.py": {
        "test_exact_native_receipt", "test_missing_skipped_or_substituted_work",
        "test_wrong_build_target_or_missing_build",
    },
    "test_sapling_recovery_mutations.py": {
        "test_later_guard_requires_unaffected_controls", "test_coupled_ock_requires_all_authentication_failures",
        "test_agreement_does_not_constrain_later_failures",
    },
    "test_sapling_recovery_source.py": {
        "test_source_archive_excludes_unrelated_and_binds_manifest", "test_mismatched_runtime_refuses_without_archive",
        "test_external_symlinks_are_not_copied", "test_reader_identity_needs_no_git_and_detects_changes",
        "test_locked_sdk_checksum_and_tar_paths",
    },
    "test_ironwood_recovery.py": {
        "test_chacha20_poly1305_rfc8439", "test_model_recovery_and_memo", "test_reordered_calls_rejected",
        "test_wrong_seed_derived_esk_rejected", "test_wrong_commitment_rejected", "test_wrong_ephemeral_key_rejected",
        "test_foreign_and_duplicate_jobs_rejected", "test_absence_has_no_fabricated_job",
        "test_summary_disagreement_rejected", "test_ciphertext_authentication",
        "test_false_cannot_identify_the_first_action", "test_script_prefix_requires_bound_recovery",
    },
    "test_ironwood_recovery_gate.py": {
        "test_poisons_preserve_job_and_have_exact_inventory", "test_late_checks_keep_earlier_calls_unchanged",
        "test_copied_trace_and_output_keep_the_corrected_index",
        "test_failure_boundaries", "test_final_candidate_publication", "test_old_rcm_request",
    },
    "test_sapling_balance.py": {
        "test_native_fixture_openings", "test_residual_signs_and_occurrences", "test_domains_and_no_wrap",
        "test_cofactor_full_group_and_subgroup", "test_same_count_evidence_substitutions",
        "test_model_finite_association_not_universal_injectivity",
    },
    "script_sigops_legacy_evidence.py": {
        "test_unchanged", "test_receipt_mutations", "test_native_no_work", "test_mutant_no_work",
        "test_decoder_no_work", "test_build_no_work", "test_driver_swaps", "test_decoder_target",
        "test_build_targets", "test_input_binding", "test_launch_contract", "test_launch_inventory",
        "test_build_output_binding", "test_sdk_configuration",
    },
    "script_sigops_route_controls.py": {
        "test_unchanged_execution", "test_missing_native_requests", "test_missing_parent_exchanges",
        "test_job_and_receipt_accounting", "test_failed_positive_script", "test_foreign_execute_context",
        "test_unrelated_snapshot_field", "test_route_case_inventory", "test_probe_interval_and_finalize",
        "test_session_termination_and_order", "test_probe_disposition", "test_failed_successor_script",
    },
    "test_script_vm_reference.py": {
        "test_inventory", "test_fixed_source_witnesses", "test_hand_derived_traces", "test_index_arity_precedes_width",
    },
    "test_script_vm_capsule.py": {
        "test_export_unpack_and_reconsume_without_original", "test_detached_positive_and_identity",
        "test_same_count_case_substitution_rejected", "test_same_count_family_substitution_rejected",
        "test_missing_and_substituted_contents_rejected", "test_resealed_positive_association_rejected",
        "test_original_path_never_falls_back", "test_omitted_source_inventory_rejected",
        "test_changed_binary_and_contract_pair_rejected", "test_unsafe_archive_members_rejected",
    },
    "test_script_sigops_reference.py": {
        "test_literal_source_witnesses", "test_inventory_and_zero_execution_rejected",
        "test_evidence_omissions", "test_faults_against_unchanged_oracle",
        "test_weakened_predicate_and_coupled_execution", "test_required_qualification_inventory",
    },
    "shielded_history_reference.py": {
        "test_base_activation_and_repeated_roots", "test_exact_events_spans_multiplicity_and_namespaces",
        "test_duplicate_rejection_and_continuation", "test_owning_parent_anchor_and_prior_roots",
        "test_exact_map_and_sequence_distinguish_substitutions",
        "test_activation_preserves_previous_pool_history_and_occurrence_identity",
        "test_inactive_and_full_history_replay",
    },
    "shielded_history_evidence.py": {
        "test_complete_pages_source_and_generation", "test_equal_count_stream_must_keep_order_and_occurrence",
        "test_continuation_requires_exact_retry_and_successor_generations",
        "test_exact_dormant_observation", "test_snapshot_and_coordinates_reject_coercion",
        "test_refusal_freshness_uses_owning_wire_nullifiers",
    },
    "note_tree_trace_regressions.py": {
        "test_retained_successes_and_parent_refusal", "test_four_original_poisons",
        "test_same_count_foreign_observation_with_corrected_context", "test_nested_schema_and_serialized_types",
        "test_native_lean_checks_causality_not_only_expected_result", "test_native_lean_early_and_hashed_refusals",
        "test_hash_refusal_requires_actual_parent_root_disagreement",
        "test_real_wire_restart_and_exceptional_zero",
    },
    "orchard_action_context.py": {
        "test_context_controls_change_the_named_ordered_fields",
        "test_context_manifest_cannot_relabel_a_different_block",
    },
    "orchard_action_omission_rehearsal_controls.py": {
        "test_fast_harness_reducer_flow_passes",
        "test_real_data_rehearsal_derives_all_expectations",
    },
    "orchard_action_omission.py": {
        "test_matrix_validation_requires_proof_binding_positive_and_final_multi_action",
        "test_same_count_semantic_controls_and_weak_checker_detector",
        "test_real_mutant_provenance_patch_reconstruction_and_cleanup",
        "test_rejects_consumed_copy_drift_unrelated_lock_drift_and_missing_patch",
        "test_failure_safe_capture_retains_incomplete_streams",
        "test_post_cleanup_replay_manifest_accounting_and_mixed_sibling",
    },
    "orchard_action_prepared.py": {
        "test_public_capture_survives_private_fixture_cleanup",
        "test_later_failure_retains_the_closed_public_capture",
        "test_missing_truncated_changed_and_summary_only_streams_are_refused",
        "test_different_session_cannot_replace_the_original",
        "test_same_count_resealed_foreign_exchange_is_refused",
        "test_omission_misattribution_is_refused_without_native_executions",
        "test_omission_inventory_rejects_duplicates_and_missing_ids",
    },
    "orchard_action_relation.py": {
        "test_exact_echo_not_just_output_or_count", "test_null_is_not_a_missing_result_or_identity",
        "test_total_primitive_canonical_field_result", "test_traces_distinguish_case_domain_and_bit_order",
    },
    "history_reference_controls.py": {
        "test_published_zip221_singleton", "test_all_versions_through_64_leaves",
        "test_omissions_and_epoch_domain", "test_compact_boundaries_and_work",
        "test_original_counts_and_post_block_roots", "test_ordered_metadata_uses_endpoints_not_extrema",
        "test_v1_v2_original_bundles",
    },
    "history_stage_runtime_controls.py": {
        "test_exact_old_and_new_epoch_trace", "test_rejects_omitted_round_and_stale_job",
        "test_rejects_same_width_lies_and_foreign_epoch", "test_rejects_different_raw_capture_or_executable",
    },
    "historical_history_evidence_controls.py": {
        "test_finalize_omission_and_substitution", "test_same_total_rounds_wrong_branch_or_preimage",
        "test_stale_identity_and_exact_echo_wrong_digest", "test_pool_result_bound_to_genuine_job_and_retained_old_history",
        "test_missing_v1_v3_or_same_format_reset", "test_structural_substitutions_keep_same_cardinality",
        "test_native_backend_identity_must_close",
    },
    "history_review_evidence_controls.py": {
        "test_full_scope_healthy_and_minimum_timestamp_positives", "test_poison_inventory",
        "test_review_reproduction_truncated_payload", "test_exact_inventory_handles_unrelated_diagnostics",
        "test_every_individual_omission_and_substitution", "test_whole_family_cannot_disappear_or_be_replaced_by_markers",
        "test_different_echo_and_same_error_is_not_the_named_case", "test_duplicate_keys_and_numeric_coercions_are_not_evidence",
    },
    "catalog_requirements.py": {
        "test_backlog_cannot_precede_a_prerequisite",
        "test_primitive_job_cannot_disappear_from_its_routes",
        "test_reviewed_zip221_locator_cannot_revert", "test_future_zip_dispositions_do_not_imply_deployment",
    },
    "catalog_views.py": {"test_semantics_view_does_not_infer_full_header_or_native_completeness"},
    "source_package_regressions.py": {
        "test_empty_export_publishes_only_the_verified_tree",
        "test_zip_source_deterministic_staging_and_failed_publish",
        "test_zip_source_boundary_defects", "test_zip_source_metadata_and_same_count_dangling_override",
    },
    "cross_pool_accounting_evidence.py": {
        "test_source_inventory_is_complete_and_separating",
        "test_source_consumer_rejects_omission_and_same_count_substitution",
        "test_projection_inventory_keeps_pool_association_and_gross_flows",
        "test_mutation_inventory_covers_each_separating_arithmetic_role",
        "test_mutation_refuses_incomplete_or_substituted_inventory",
        "test_mutation_refuses_wrong_schema_types_and_duplicate_keys",
        "test_mutation_refuses_reject_all_unrelated_change_and_wrong_stage",
        "test_mutation_separates_execution_failure_and_blocked_run",
        "test_mutation_requires_precise_impact_and_unchanged_positive",
        "test_source_witnesses_reject_wrong_sign_schedule_and_fee_stage",
    },
    "cross_pool_mixed_evidence.py": {
        "test_ordered_flow_keeps_gross_pool_contributions_and_fee",
        "test_inventory_and_same_count_occurrence_substitution_are_rejected",
        "test_synthetic_equal_bytes_keep_disabled_zero_balance_namespaces_separate",
        "test_supplied_total_witness_requires_late_amount_branch_and_healthy_retry",
        "test_exact_sprout_mapping_rejects_same_key_payload_and_silent_extra",
        "test_snapshot_schema_and_trace_reference_refuse_malformed_state",
        "test_sprout_append_requires_associated_parent_and_installed_tree",
    },
    "v6_original_reference_controls.py": {
        "test_frozen_ids_families_and_strict_requests",
        "test_every_frozen_expectation_is_rederived_from_its_original_request",
        "test_successes_bind_complete_physical_views_and_opaque_reconstruction",
        "test_mandatory_zero_ironwood_count_and_present_zero_tail_remain_distinct",
        "test_pool_and_occurrence_swaps_are_detected_by_frozen_source_records",
        "test_all_format_and_late_v6_blocks_bind_every_occurrence",
        "test_deliberate_envelope_compactsize_and_truncation_controls_have_individual_codes",
        "test_budget_dimensions_are_independent",
        "test_same_shape_pools_retain_distinct_rich_signed_payloads",
        "test_r3_refusal_precedence_matrix_is_physically_first",
        "test_r5_boundary_and_compactsize_witnesses_are_content_distinct",
        "test_retained_originals_have_frozen_manifest_index_block_and_slice_bindings",
        "test_native_cases_remain_original_or_single_explicit_original_byte_edits",
    },
    "v6_original_runner_controls.py": {
        "test_case_inventory_rejects_all_omitted_pool_and_multiple_v6_substitutions",
        "test_native_inventory_rejects_omitted_or_duplicate_originals",
        "test_genuine_multiple_v6_positive_precedes_all_poison_controls",
        "test_poison_consumer_rejects_missing_duplicate_or_wrong_target",
        "test_reconcile_rejects_duplicate_ids_types_and_unexpected_records",
        "test_invoke_rejects_unbound_or_duplicate_json_process_evidence",
        "test_binding_consumer_rejects_stale_source_dependency_and_executable",
        "test_mutation_consumer_rejects_missing_or_fabricated_work",
        "test_mutation_consumer_accepts_complete_hash_bound_evidence",
        "test_mutation_consumer_rejects_empty_hash_bound_witness",
        "test_mutation_consumer_rejects_unrelated_hash_bound_witness_error",
        "test_mutation_consumer_rejects_malformed_hash_bound_witness_json",
        "test_mutation_consumer_rejects_truncated_hash_bound_witness_json",
        "test_mutation_consumer_rejects_extra_hash_bound_witness_error",
        "test_mutation_consumer_rejects_contradictory_claimed_witness_summary",
        "test_mutation_consumer_rejects_substituted_build_step",
        "test_mutation_consumer_rejects_reordered_build_steps",
        "test_mutation_consumer_rejects_duplicate_build_step",
        "test_mutation_consumer_rejects_inconsistent_module_inventory",
        "test_mutation_consumer_rejects_compiler_outside_selected_context",
        "test_mutation_consumer_rejects_nonempty_irrelevant_patch",
        "test_mutation_consumer_rejects_proof_build_omission",
        "test_mutation_consumer_rejects_contradictory_witness_stderr",
        "test_mutation_consumer_rejects_producer_plan_omitting_an_intermediate_proof",
        "test_mutation_consumer_rejects_error_in_successful_build_log",
        "test_mutation_consumer_rejects_fatal_build_stderr",
        "test_mutation_consumer_rejects_failed_baseline_build_log",
        "test_mutation_consumer_rejects_empty_compiled_proof_root",
        "test_mutation_consumer_rejects_unloadable_compiled_proof_root",
        "test_checked_writer_inventory_rejects_missing_case_and_changed_expected_bytes",
    },
    "mixed_block_reference_controls.py": {
        "test_static_identity_set_and_semantic_boundaries",
        "test_frozen_whole_block_anchors_match_complete_observations",
        "test_every_positive_has_exact_complete_occurrences_and_dto_fields",
        "test_header_identity_and_raw_fingerprint_use_different_hex_conventions",
        "test_effective_v2_raw_words_five_and_six_are_not_flagged_formats",
        "test_positive_orchard_bundle_uses_the_admitted_flag_subset",
        "test_authorization_tree_uses_ff_placeholders_leaf_padding_and_raw_child_order",
        "test_tree_shapes_repetition_and_named_observations_are_distinct",
        "test_non_tail_duplicate_is_not_the_historical_tail_mutation",
        "test_auth_only_change_preserves_effect_root_but_changes_authorization_root",
        "test_parent_context_and_zero_terminator_are_bound_to_the_combined_message",
        "test_offset_exact_binds_original_spans",
        "test_refusals_are_prehash_and_modelled_individually",
        "test_negative_witnesses_bind_original_prefix_and_failure_sites",
        "test_negative_witnesses_reject_rotated_early_failures",
        "test_nested_noncanonical_compact_is_distinct_from_late_truncation",
        "test_leading_zero_fingerprint_is_raw_and_distinct_from_header_identity",
        "test_trace_is_grouped_raw_and_reuses_a_computed_observation",
        "test_pinned_public_native_overlap_is_eligible_but_not_contextual_admission",
        "test_complete_v6_dto_is_bound_to_independently_decoded_source_fields",
        "test_v6_leaves_distinguish_real_authorization_odd_parity_and_repeated_ordinals",
        "test_v6_auth_only_proof_change_preserves_effects_and_shifts_later_source_intervals",
        "test_v6_blake_transport_version_is_explicit_while_v5_and_sha_stay_legacy",
    },
    "mixed_block_integrity.py": {
        "test_intact_observations_are_accepted",
        "test_missing_and_count_preserving_duplicate_cases_are_rejected",
        "test_missing_tree_and_combined_layers_are_rejected",
        "test_coordinate_corrected_donor_is_rejected",
        "test_foreign_header_and_suffix_are_rejected",
        "test_header_negatives_cannot_be_credited_before_combination",
        "test_native_record_comparison_is_complete",
        "test_stale_source_profile_contract_or_provider_is_rejected",
    },
    "mixed_block_runner_controls.py": {
        "test_intact_ordinary_runner_credits_separate_control_executions",
        "test_runner_rejects_missing_or_count_preserving_transport_launches",
        "test_runner_rejects_a_summary_or_stale_transcript_in_place_of_launch",
        "test_runner_rejects_missing_live_poisons_even_with_executed_unit_tests",
        "test_direct_slot_evidence_cannot_cover_a_missing_prepared_family",
        "test_runner_rejects_early_site_and_count_preserving_negative_substitutions",
        "test_runner_rejects_the_right_refusal_at_the_wrong_occurrence",
        "test_count_preserving_v5_only_inputs_cannot_replace_multi_v6",
        "test_genuine_scope_requires_bound_completion_and_nu7",
        "test_exact_sha256d_inventory_rejects_the_executed_single_sha_role",
        "test_mixed_accounting_does_not_count_overlapping_families_or_unsent_results_as_commands",
    },
    "mixed_block_context_regressions.py": {
        "test_retained_session_requires_poison_preservation_and_followup_consumption",
        "test_activation_constructs_the_old_root_before_the_new_epoch_root",
        "test_v6_pool_coverage_distinguishes_omitted_bundles_and_unflagged_aliases",
        "test_foreign_history_echo_cannot_pass_truthful_trace",
        "test_v5_compact_reader_rejects_noncanonical_wire",
    },
    "zip244_inventory_controls.py": {
        "test_exact_independent_inventory_accepts_the_canonical_cases",
        "test_omitted_frozen_slot_is_rejected",
        "test_preserved_id_duplicate_literal_is_rejected",
        "test_label_preserved_context_substitution_is_rejected",
        "test_missing_shielded_context_subfamily_is_rejected",
        "test_omitted_or_reversed_distinguishing_pair_is_rejected",
        "test_generator_omission_fails_through_the_ordinary_gate_runner",
        "test_comparator_omission_fails_through_the_ordinary_gate_runner",
        "test_pinned_single_cannot_bless_an_earlier_lean_refusal",
        "test_context_refusals_do_not_credit_other_boundaries",
        "test_refusal_policy_bypass_fails_through_the_ordinary_gate_runner",
        "test_native_comparator_omission_fails_through_the_ordinary_gate_runner",
        "test_native_applicability_suppression_fails_through_the_ordinary_gate_runner",
        "test_individual_native_applicability_cannot_be_suppressed",
        "test_post_validation_cull_fails_before_subprocess_dispatch",
        "test_generated_lane_lineage_binds_jobs_source_context_and_exclusions",
        "test_launched_failure_retains_raw_output_without_association",
        "test_native_response_omission_substitution_and_comparison_skip_are_distinct",
    },
    "zip244_semantic_obligations.py": {
        "test_exact_independent_semantic_obligations_accept",
        "test_259_row_reproduction_fails_at_semantic_inventory_boundary",
        "test_every_curated_cell_is_required_even_when_its_family_remains",
        "test_original_id_cannot_hide_a_duplicate_request",
        "test_tag_ciphertext_offset_and_decoded_width_must_match_the_cell",
        "test_label_preserved_empty_source_substitutions_are_rejected",
        "test_same_length_and_wrong_class_shielded_substitutions_are_rejected",
        "test_typed_native_declarations_are_independently_bound",
        "test_fresh_upstream_generator_preserves_independent_obligations",
        "test_upstream_spend_only_equals_empty_is_rejected_before_dispatch",
        "test_upstream_equalized_sapling_proof_order_is_rejected",
        "test_upstream_sapling_scalar_boundary_mutation_is_rejected",
        "test_upstream_bounded_surrounding_mutation_is_rejected",
        "test_typed_native_source_qualification_precedes_eligibility",
    },
    "zip244_prepared_controls.py": {
        "test_exact_compiled_context_rows_are_accepted",
        "test_missing_context_record_is_rejected",
        "test_duplicate_context_record_is_rejected",
        "test_substituted_context_record_is_rejected",
        "test_false_context_record_is_rejected",
    },
    "zip244_transport_controls.py": {
        "test_complete_campaign_pairs_obligations_to_invocations",
        "test_gate_rejects_omitted_original_campaign_after_later_checks",
        "test_one_leaf_or_primitive_obligation_cannot_disappear",
        "test_duplicate_and_count_preserving_substitution_are_rejected",
        "test_id_does_not_cover_foreign_selector_outcome_or_command",
        "test_missing_command_is_not_completion",
        "test_job_trace_cannot_earn_other_same_code_credits",
        "test_earlier_sibling_cannot_mask_targeted_association",
        "test_exact_echo_must_isolate_one_false_digest",
    },
    "v5_zip244_reference.py": {
        "test_compact_size_reader_accepts_exact_width_boundaries",
        "test_zero_overlong_compact_reproductions_are_source_refusals",
        "test_truncated_extended_compact_prefix_is_a_source_refusal",
        "test_noncanonical_compact_cases_cover_all_v5_fields_and_live_operations",
        "test_orchard_proof_length_remains_an_opaque_raw_source_field",
        "test_signed_previous_outputs_cover_exact_i64_messages_and_native_domain",
        "test_signed_negative_fixture_rejects_reference_range_narrowing",
        "test_signed_malformed_json_translation_and_native_exclusion_are_input_derived",
        "test_signed_acp_unselected_values_are_equal_only_after_actual_comparison",
        "test_signed_obligation_registry_rejects_id_preserved_value_and_ordinal_substitutions",
        "test_signed_validator_accepts_r3_job_normalization_but_not_noninteger_jobs",
    },
    "utxo_provenance_controls.py": {
        "test_six_disjoint_transaction_domains_and_exact_intervals",
        "test_existing_mixed_bytes_preserve_repeated_occurrences_without_authorization_claim",
        "test_genesis_empty_and_exact_original_identity",
        "test_modern_vector_order_selection_shielded_and_anyonecanpay",
        "test_script_boundary_skips_numbering_and_accounting",
        "test_lifetime_reuse_and_parent_id_vacancy",
        "test_input_cut_refusals_and_configured_maturity",
        "test_permuted_inputs_are_not_inferred_from_net_inventory",
        "test_exact_snapshot_and_native_scope",
        "test_keyed_snapshot_requires_encoding_even_at_genesis",
        "test_keyed_snapshot_distinguishes_relocations_and_swaps",
        "test_correct_key_changed_or_missing_fields",
        "test_same_length_and_tip_do_not_bind_alternate_parent",
        "test_missing_and_duplicate_pages_on_a_real_second_boundary",
        "test_header_window_is_bounded_but_original_prefix_is_complete",
        "test_native_rejection_must_end_at_the_targeted_job",
        "test_execution_report_rejects_omitted_and_substituted_evidence",
    },
    "utxo_provenance_inventory_controls.py": {
        "test_exact_reviewed_consumer_ids_and_coordinates",
        "test_plan_rejects_all_v6_consumers_omitted",
        "test_plan_rejects_only_shielded_consumer_omitted",
        "test_plan_rejects_same_count_duplicate_transparent",
        "test_plan_rejects_wrong_original_occurrence",
        "test_collection_rejects_missing_actual_observation",
        "test_plan_rejects_missing_snapshot_or_competing_candidate",
        "test_representation_domains_reject_omission_and_substitution",
    },
    "adversarial_controls.py": {
        "test_edit_cannot_escape_into_an_attributed_or_meta_declaration",
        "test_same_verdict_does_not_hide_changed_decoded_input",
        "test_changed_operator_commitment_refuses_to_run",
        "test_omitted_required_positive_blocks_fast_command_before_build",
        "test_same_count_substitution_and_generated_shortfall_fail",
        "test_unreviewed_fast_operator_removal_cannot_redefine_the_gate",
        "test_parallel_mutations_preserve_receipt_order_and_resource_scope",
        "test_monitor_refusal_survives_serial_and_spawned_workers",
    },
    "review_capsule_controls.py": {
        "test_known_consistent_nu63_activation_predecessor_passes",
        "test_nu7_shape_passes_with_full_retained_header_context",
        "test_peer_component_digest_disagreement_fails",
        "test_duplicate_component_cannot_hide_missing_ironwood_nullifiers",
        "test_reserve_scalar_must_match_both_identities",
        "test_missing_logical_reserve_fails",
        "test_legacy_28_header_cache_fails",
        "test_multiplicity_count_and_whole_digest_controls_fail",
        "test_original_selected_manifest_digest_rejects_byte_tampering",
        "test_selected_nu7_capsule_rejects_reselected_peer_component_digest",
        "test_selected_nu7_capsule_rejects_reselected_duplicate_namespace",
        "test_selected_nu7_capsule_rejects_reselected_contradictory_scalar",
        "test_selected_nu7_capsule_rejects_reselected_duplicate_source",
        "test_selected_nu7_manifest_digest_rejects_byte_tampering",
        "test_selected_nu7_capsule_rejects_reselected_native_mutation_raw",
        "test_selected_nu7_capsule_rejects_missing_primary_positive_fee_repair",
        "test_selected_nu7_capsule_rejects_primary_repair_substituted_by_fee_negative",
        "test_selected_nu7_capsule_rejects_primary_repair_from_unrelated_parent",
        "test_selected_nu7_capsule_rejects_contradictory_primary_fee_accounting",
        "test_selected_nu7_capsule_rejects_primary_ledger_observation_substitution",
        "test_selected_nu7_capsule_rejects_fee_parent_snapshot_substitution",
        "test_selected_nu7_capsule_rejects_fee_overclaim_substitution",
        "test_selected_nu7_capsule_rejects_reselected_activation_seed_parent",
        "test_selected_nu7_capsule_rejects_reselected_reissuance_parent_accounting",
    },
    "offline_config_regressions.py": {
        "test_detects_authoring_drift_and_every_edited_output",
        "test_invalid_authored_fields_do_not_regenerate_outputs",
        "test_exchange_never_coerces_omits_or_accepts_duplicate_fields",
        "test_generation_is_path_independent_without_native_or_lean_tools",
    },
    "measure_mainnet_stage_regressions.py": {
        "test_missing_and_denied_children_interface_never_spawn",
        "test_readable_empty_children_interface_allows_runner",
        "test_children_enumeration_lost_during_stop_is_not_reaping",
        "test_orphaned_separate_session_ignoring_term_is_reaped",
        "test_stage_deadline_cleans_term_ignoring_runner",
        "test_disk_budget_crossing_is_live_and_persisted",
        "test_filesystem_reserve_stops_before_spawn",
        "test_external_sigterm_persists_cancellation",
        "test_completed_runner_error_is_not_reclassified",
        "test_memory_guard_and_canopy_supervisor_receipt",
    },
    "mainnet_canopy_preflight_regressions.py": {
        "test_ack_then_eof_allows_clean_database_exit",
        "test_ack_is_not_success_when_exit_exceeds_the_bound",
        "test_ack_is_not_success_after_unsolicited_output_or_nonzero_exit",
    },
}


def require(condition: bool, detail: str) -> None:
    if not condition:
        raise QualificationError(detail)


def parse_unittest_count(transcript: str, label: str) -> tuple[int, int]:
    ran = re.search(r"^Ran (\d+) tests? in ", transcript, re.MULTILINE)
    require(ran is not None, f"{label}: unittest did not report executed tests")
    skipped = re.search(r"skipped=(\d+)", transcript)
    total = int(ran.group(1))
    skipped_count = int(skipped.group(1)) if skipped else 0
    require(total > skipped_count, f"{label}: all unittest controls were skipped")
    return total, skipped_count


def run_process(root: Path, output: Path, label: str, argv: list[str], cases: list[dict[str, Any]], *,
                timeout: float | None = None, check: bool = True, env: dict[str, str] | None = None,
                resource_limit: tuple[int, int] | None = None, stdin: Path | None = None,
                read_transcript: bool = True) -> tuple[str, str, int]:
    stdout = output / f"{label}.stdout.log"
    stderr = output / f"{label}.stderr.log"
    input_identity = identity(stdin) if stdin is not None else None
    expired = False
    exceeded = None
    rss_peak, process_peak = 0, 0
    monitor = (runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/measure_mainnet_stage.py"))
               if resource_limit is not None and sys.platform == "linux" else None)
    if resource_limit is not None and timeout is None:
        raise ValueError("resource-supervised controls require a wall-clock limit")
    with (stdin.open("rb") if stdin is not None else nullcontext(subprocess.DEVNULL)) as source, \
            stdout.open("xb") as out, stderr.open("xb") as err:
        if timeout is None:
            status = subprocess.run(argv, cwd=root, stdin=source, stdout=out, stderr=err, env=env).returncode
        else:
            with subprocess.Popen(argv, cwd=root, stdin=source, stdout=out, stderr=err,
                                  start_new_session=True, env=env) as process:
                try:
                    if monitor is None:
                        process.wait(timeout=timeout)
                    else:
                        deadline = time.monotonic() + timeout
                        while process.poll() is None:
                            try:
                                children = monitor["descendant_processes"]()
                                rss = sum(monitor["process_rss"](child) for child in children)
                            except monitor["OperationalStop"] as error:
                                # run_path's exception class cannot cross a spawned process pool.
                                raise ProcessSupervisionError(f"{label}: supervision failed: {error}") from error
                            rss_peak, process_peak = max(rss, rss_peak), max(len(children), process_peak)
                            memory, processes = resource_limit
                            if rss > memory or len(children) > processes:
                                exceeded = f"sampled children: {len(children)} processes and {rss} resident bytes"
                                break
                            remaining = deadline - time.monotonic()
                            if remaining <= 0:
                                expired = True
                                break
                            try:
                                process.wait(timeout=min(0.25, remaining))
                            except subprocess.TimeoutExpired:
                                continue
                except subprocess.TimeoutExpired:
                    expired = True
                finally:
                    if process.returncode is None:
                        try:
                            os.killpg(process.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        process.wait()
                status = process.returncode
    transcript = ""
    if read_transcript:
        transcript = stdout.read_text(encoding="utf-8", errors="replace") + stderr.read_text(encoding="utf-8", errors="replace")
    cases.append({"label": label, "command": argv, "exitCode": status,
                  "stdout": identity(stdout), "stderr": identity(stderr)})
    if input_identity is not None:
        cases[-1]["stdin"] = input_identity
        require(identity(stdin) == input_identity, f"{label}: standard input changed during execution")
    if timeout is not None:
        cases[-1].update(timeoutSeconds=timeout, timedOut=expired)
    if resource_limit is not None:
        cases[-1].update(resourceScope="sampled-Linux-child-tree" if monitor else "not-measured-on-this-platform",
                         maxResidentBytes=resource_limit[0], maxProcesses=resource_limit[1],
                         sampledResidentBytes=rss_peak if monitor else None, sampledProcesses=process_peak if monitor else None)
    if exceeded is not None:
        raise ProcessResourceLimit(f"{label}: {exceeded}; see {stderr}")
    if expired:
        raise ProcessDeadline(f"{label}: exceeded {timeout:g}s; see {stderr}")
    if check:
        require(status == 0, f"{label}: process exited {status}; see {stderr}")
    return transcript, str(stdout), status


def run_unittest_controls(root: Path, output: Path, *, gate: str, tests: tuple[str, ...], family: str,
                          script_args: dict[str, tuple[str, ...]] | None = None
                          ) -> tuple[dict[str, int], list[dict[str, Any]], list[dict[str, Any]]]:
    cases: list[dict[str, Any]] = []
    artifacts: list[dict[str, Any]] = []
    executed = 0
    for filename in tests:
        script = root / "tests" / filename
        require(script.is_file(), f"{gate}: required control script is missing: {script}")
        argv = [sys.executable, "-B", str(script), *(script_args or {}).get(filename, ()), "-v"]
        transcript, _, _ = run_process(root, output, script.stem, argv, cases)
        total, skipped = parse_unittest_count(transcript, script.stem)
        require(skipped == 0, f"{script.stem}: mandatory unittest controls were skipped")
        passed = set(re.findall(r"^(test_[a-zA-Z0-9_]+) \(.+\) \.\.\. ok$", transcript, re.MULTILINE))
        missing = MANDATORY_CASES.get(filename, set()) - passed
        require(not missing, f"{script.stem}: mandatory unittest controls did not execute successfully: {sorted(missing)}")
        cases[-1].update(script=identity(script), testsRun=total, skipped=skipped, executions=total,
                         passedCases=sorted(passed))
        executed += total - skipped
    require(executed > 0, f"{gate}: no control test executed")
    return {family: executed}, cases, artifacts


def run_lean_integrity(root: Path, output: Path) -> tuple[dict[str, int], list[dict[str, Any]], list[dict[str, Any]]]:
    cases: list[dict[str, Any]] = []
    observed = set()
    for filename in ("lean_integrity_mutations.py", "offline_policy_drift.py", "upgrade_identity_lean_controls.py"):
        script = root / "tests" / filename
        require(script.is_file(), f"lean-integrity: required control script is missing: {script}")
        transcript, _, _ = run_process(root, output, script.stem, [sys.executable, "-B", str(script)], cases)
        cases_seen = re.findall(r"^rejected: (.+?) \(", transcript, re.MULTILINE)
        if filename == "lean_integrity_mutations.py":
            require("passed: alternate private proof (unchanged logical contract)" in transcript,
                    "lean-integrity: alternate private proof did not pass")
        require(len(cases_seen) == len(set(cases_seen)) and not observed.intersection(cases_seen),
                f"lean-integrity: duplicate mutation receipt in {filename}")
        cases[-1].update(script=identity(script), mutations=sorted(cases_seen), executions=len(cases_seen))
        observed.update(cases_seen)
    require(observed == MUTATION_CONTROLS,
            f"lean-integrity: actual mutation controls differ: missing={sorted(MUTATION_CONTROLS - observed)}, extra={sorted(observed - MUTATION_CONTROLS)}")
    return {"elaborated-mutations": len(observed)}, cases, [row[key] for row in cases for key in ("stdout", "stderr")]


def load_json(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_bytes())
    except (OSError, json.JSONDecodeError) as error:
        raise QualificationError(f"invalid required receipt {path}: {error}") from error
    require(isinstance(value, dict), f"required receipt is not an object: {path}")
    return value


def run_historical_retention(root: Path, output: Path, arguments: argparse.Namespace) -> tuple[dict[str, int], list[dict[str, Any]], list[dict[str, Any]]]:
    script = root / "tests" / "historical_retention.py"
    require(script.is_file(), f"historical-retention: required control script is missing: {script}")
    result = output / "retention"
    argv = [sys.executable, "-B", str(script), "--runner", str(arguments.runner), "--worker", str(arguments.worker),
            "--source-archives", str(arguments.source_archives), "--inputs", str(arguments.inputs), "--output", str(result),
            "--canopy-adapter", str(arguments.canopy_adapter)]
    cases: list[dict[str, Any]] = []
    run_process(root, output, script.stem, argv, cases)
    receipt_path = result / "retention-verification.json"
    receipt = load_json(receipt_path)
    pairs = receipt.get("pairs")
    require(receipt.get("status") == "passed" and isinstance(pairs, dict) and set(pairs) == {"fast", "canopy", "nu6", "nu63"},
            "historical-retention: missing configured parity receipts")
    for profile in ("fast", "canopy", "nu6", "nu63"):
        pair = pairs[profile]
        require(isinstance(pair, dict) and type(pair.get("originalBlocksIncludingGenesis")) is int
                and pair["originalBlocksIncludingGenesis"] > 1 and type(pair.get("comparisonCount")) is int
                and pair["comparisonCount"] > 0,
                f"historical-retention: {profile} parity did not execute a positive original/comparison population")
        for variant in ("full", "compact"):
            invocation = pair.get(variant, {})
            command = invocation.get("command") if isinstance(invocation, dict) else None
            require(isinstance(command, list) and command[:1] == [str(arguments.runner)]
                    and command[command.index("--worker") + 1] == str(arguments.worker)
                    and command[command.index("--canopy-adapter") + 1] == str(arguments.canopy_adapter),
                    f"historical-retention: {profile} {variant} did not use the just-built runner, worker, and Canopy reference")
    require(receipt.get("runnerSha256") == identity(arguments.runner, executable=True)["sha256"],
            "historical-retention: result receipt does not bind the just-built runner")
    mismatch = receipt.get("mismatch")
    require(isinstance(mismatch, dict) and mismatch.get("label") == "handoff_parent" and mismatch.get("scratchRemoved") is True
            and type(mismatch.get("height")) is int and mismatch["height"] >= 0,
            "historical-retention: real Canopy handoff mismatch was not rejected")
    scope = receipt.get("scope")
    require(isinstance(scope, str) and scope,
            "historical-retention: receipt does not report its limited reproduction scope")
    families = {f"{profile}-parity": 1 for profile in pairs} | {"handoff-mismatch": 1}
    cases[-1].update(script=identity(script), receipt=identity(receipt_path), scope=scope,
                     executions=sum(families.values()), outcomes=families)
    diagnostic = Path(mismatch["diagnostic"])
    require(diagnostic.is_file(), "historical-retention: mismatch diagnostic is absent")
    return (families, cases,
            [cases[-1]["stdout"], cases[-1]["stderr"], cases[-1]["receipt"], identity(diagnostic)])


def run_action_source_refusal(root: Path, output: Path, case: str, test: str) -> tuple[dict, list[dict]]:
    from execution import rust_tests

    target = "historical-canopy-reference"
    counts, executable, receipt = rust_tests(
        root, output, ["--manifest-path", str(root / "crates/offline-native/Cargo.toml"), "--bin", target],
        target, {test: case})
    require(counts == {case: 1}, "missing native Action source-check refusal")
    report = load_json(Path(receipt["path"]))
    result, = report["results"]
    logs = {stream: identity(output / f"{target}.build.{suffix}")
            for stream, suffix in (("stdout", "jsonl"), ("stderr", "log"))}
    commands = [{"command": report["buildCommand"], "exitCode": 0, **logs},
                {"command": result["command"], "exitCode": result["exitCode"], "receipt": receipt}]
    return {"id": case, "test": test, "executions": 1, "executable": executable, "receipt": receipt,
            "commands": commands, "outcome": "refused", "stage": "source-plan",
            "scope": "structural source/provider disagreement"}, [receipt, *logs.values()]


def run_historical_adversarial(root: Path, output: Path, arguments: argparse.Namespace
                               ) -> tuple[dict[str, int], list[dict], list[dict]]:
    import catalog
    from historical_adversarial import INDEPENDENT_RULE_PROOFS, command, required_operators, settings
    from historical_native_mutation import NATIVE_EXPERIMENTS
    from historical_cases import require_completed
    from historical_evidence_controls import qualify, reject_boundary_omissions, reject_moving_reference
    from historical_nullifier_reference import COMPARISON_CASES, SCOPE
    from integrity import read_contract
    from observations import source_closure
    from zpoon import toolchain_identities

    digest = read_contract(root / "requirements/current-contract.json")["digest"]
    selected = catalog.load(root)["scenarios"]
    requirements = [row for row in selected if row.get("selector") == "configured-regtest-nu6"]
    observed = load_json(arguments.nu6_observation)
    reference = identity(arguments.pool_reference, executable=True)
    require(reference in observed["executables"], "the adversarial reference did not execute in the genuine NU6 run")
    nullifier_reference = identity(arguments.canopy_adapter, executable=True)
    require(nullifier_reference in observed["executables"],
            "the nullifier reference did not execute in the genuine NU6 run")
    source = source_closure(root)
    evidence = qualify(arguments.nu6_observation, contract=digest, source=source,
                       toolchains=toolchain_identities(native=True), required=requirements)
    pool_candidate, = [item for item in observed["executables"] if Path(item["path"]).name == "historical_pool_fold_probe"]
    evidence.append(reject_moving_reference(output, pool_candidate, reference))
    campaign = output / "campaign"
    result = command(root, campaign, digest=digest, tier="mandatory", reference=arguments.pool_reference,
                     evidence=evidence, nu6_observation=arguments.nu6_observation,
                     nu62_observation=arguments.nu62_observation,
                     nu63_observation=arguments.nu63_observation,
                     nu7_observation=arguments.nu7_observation,
                     nullifier_reference=arguments.canopy_adapter)
    require(result["sourceSha256"] == source and result["selection"] == "complete",
            "campaign source changed or did not run the complete selection")
    require(result["status"] == "passed", result.get("failure", {}).get("diagnostic", "historical adversarial failure"))
    require(set(result["nativeScope"]) == {"paired-Zebra-pool-components", SCOPE,
                                          *(experiment.scope for experiment in NATIVE_EXPERIMENTS)},
            "campaign did not execute every required native evidence scope")
    comparison = result["nullifierComparison"]
    require(comparison["referenceExecutable"] == nullifier_reference
            and [row["id"] for row in comparison["cases"]] == list(COMPARISON_CASES),
            "Zebra nullifier comparison did not bind the required executable and V4 cases")
    _, seed, generated = settings(root, "mandatory")
    neutral, = [scenario["neutral_campaign"] for scenario in selected if scenario["id"] == catalog.ADVERSARIAL_SCENARIO]
    require_completed(neutral, result["plannedCases"], result["cases"], seed=seed, generated=generated)
    rows = result["experiments"]
    expected_operators = required_operators()
    require([row["id"] for row in rows] == list(expected_operators)
            and all(row["outcome"] == expected_operators[row["id"]] for row in rows),
            "mandatory semantic experiment identities or outcomes differ")
    boundary_controls = reject_boundary_omissions(
        arguments.nu63_observation, [row for row in selected if row.get("selector") == "configured-regtest-nu63"],
        campaign / "adversarial.json", rows, expected_operators)
    groups = {"implementation-only": "implementation-mutations", "coupled-source-execution": "coupled-mutations",
              "native-boundary": "native-boundary-mutations", "evidence-consumer": "evidence-consumer-controls",
              "oracle-expectation": "oracle-expectation-controls", "source-only": "source-domain-mutations",
              "profile-validation": "profile-validation-mutations"}
    families = {value: 0 for value in groups.values()}
    families["independent-component-cases"] = len(result["cases"]["executed"])
    families["compiled-difficulty-countermodels"] = sum("difficultyCountermodel" in row for row in rows)
    cases = [{"id": row["id"], "domain": row["domain"], "obligation": row["obligation"],
              "observationLevel": row["observationLevel"], "outcome": row["observed"]["outcome"],
              "inputSha256": row["inputSha256"], "observedSha256": row["observedSha256"], "executions": 1}
             for row in result["cases"]["executed"]]
    artifacts = [identity(campaign / "adversarial.json")]
    families["zebra-v4-nullifier-uniqueness"] = len(comparison["cases"])
    cases.extend({"id": "zebra-" + row["id"], "domain": "transition", "obligation": row["obligation"],
                  "observationLevel": "component", "scope": SCOPE, "executions": 1,
                  "inputSha256": row["commonInputSha256"], "outcome": row["reference"]["observed"]["outcome"],
                  "category": row["reference"]["observed"]["category"]} for row in comparison["cases"])
    for row in [*rows, *result["evidenceControls"], *boundary_controls]:
        families[groups[row["class"]]] += 1
        cases.append({"id": row["id"], "class": row["class"], "outcome": row["outcome"],
                      "observationLevel": row["observationLevel"], "executions": 1,
                      **{key: row[key] for key in ("mutationStage", "mutationObservationScope") if key in row}})
        artifacts.extend(row[field] for field in ("patch", "mutantExecutable", "report", "selectedWire") if field in row)
        if row["id"] in INDEPENDENT_RULE_PROOFS:
            artifacts.extend(row["commands"][0][stream] for stream in ("stdout", "stderr"))
        elif row["class"] == "native-boundary":
            artifacts.extend(command[stream] for command in row["commands"] for stream in ("stdout", "stderr"))
        artifacts.extend(side["script"] for side in row.get("genesis", {}).values())
        for key in ("accountingCountermodel", "difficultyCountermodel"):
            for side in row.get(key, {}).values():
                artifacts.extend((side["script"], side["compilation"]["stdout"], side["compilation"]["stderr"]))
        if row["outcome"] == "integrity-detection":
            artifacts.extend(binding["after"] for binding in row["bindings"].values())
    artifacts.extend(item for item in result["frozen"] if Path(item["path"]).is_relative_to(output))
    return families, cases, artifacts


def run_sapling_recovery(root: Path, output: Path, arguments: argparse.Namespace):
    import sapling_recovery_qualification
    return sapling_recovery_qualification.run(root, output, arguments)


def command_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    subcommands = parser.add_subparsers(dest="gate", required=True)
    subcommands.add_parser("catalog-integrity")
    subcommands.add_parser("lean-integrity")
    import script_sigops_qualification as sigops
    sigops.arguments(subcommands.add_parser(sigops.GATE))
    import script_vm_qualification as script_vm
    script_vm.arguments(subcommands.add_parser(script_vm.GATE))
    import sapling_tree_qualification as sapling_tree
    sapling_tree.arguments(subcommands.add_parser(sapling_tree.GATE))
    import sapling_provenance_qualification as provenance
    provenance.arguments(subcommands.add_parser(provenance.GATE))
    import branch_qualification as branch
    branch.arguments(subcommands.add_parser(branch.GATE))
    import seed_qualification as seed
    seed.arguments(subcommands.add_parser(seed.GATE))
    import work_qualification as work_selection
    work_selection.arguments(subcommands.add_parser(work_selection.GATE))
    recovery = subcommands.add_parser("sapling-coinbase-recovery")
    recovery.add_argument("--authority", type=Path, required=True)
    recovery.add_argument("--corpus", type=Path, required=True)
    recovery.add_argument("--sapling-recovery-fixtures", type=Path, required=True)
    recovery.add_argument("--expected-contract-digest", required=True)
    recovery.set_defaults(run_component=run_sapling_recovery)
    import concrete_blake_qualification as concrete_blake
    concrete_blake.arguments(subcommands.add_parser(concrete_blake.GATE))
    import history_mmr_qualification
    history = subcommands.add_parser(history_mmr_qualification.GATE)
    history.set_defaults(run_component=history_mmr_qualification.run)
    history.add_argument("--history-component", type=Path, required=True)
    history.add_argument("--blake-backend", type=Path, required=True)
    history.add_argument("--lake", default="lake")
    import historical_note_tree_qualification
    note_tree = subcommands.add_parser(historical_note_tree_qualification.GATE)
    note_tree.set_defaults(run_component=historical_note_tree_qualification.run)
    note_tree.add_argument("--note-tree-component", type=Path, required=True)
    note_tree.add_argument("--note-tree-backend", type=Path, required=True)
    import sapling_qualification as sapling
    import ironwood_recovery_qualification as recovery
    for component in (sapling, recovery):
        inputs = subcommands.add_parser(component.GATE)
        inputs.set_defaults(run_component=component.run)
        for field in ("mixed-probe", "sha-backend", "blake-backend", "note-tree-backend",
                      "action-context-generator", "inputs", "nu63-observation"):
            inputs.add_argument("--" + field, type=Path, required=True)
        if component is sapling:
            inputs.add_argument("--sapling-boundary", type=Path, required=True)
        else:
            inputs.add_argument("--nu7-observation", type=Path, required=True)
        inputs.add_argument("--toolchains", required=True)
    import utxo_provenance_component
    utxos = subcommands.add_parser(utxo_provenance_component.GATE)
    utxos.set_defaults(run_component=utxo_provenance_component.run)
    utxos.add_argument("--utxo-component", type=Path, required=True)
    import nu8_capability_qualification as nu8
    boundary = subcommands.add_parser(nu8.GATE)
    boundary.set_defaults(run_component=nu8.run)
    nu8.arguments(boundary)
    import v7_qualification
    v7 = subcommands.add_parser("v7-envelope")
    v7.set_defaults(run_component=v7_qualification.run)
    v7.add_argument("--v7-probe", type=Path, required=True)
    v7.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                    required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import v7_shielded_qualification as shielded
    payloads = subcommands.add_parser(shielded.GATE)
    payloads.set_defaults(run_component=shielded.run)
    payloads.add_argument("--shielded-probe", type=Path, required=True)
    payloads.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                          required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import v7_transparent_qualification as transparent
    typed = subcommands.add_parser(transparent.GATE)
    typed.set_defaults(run_component=transparent.run)
    typed.add_argument("--shielded-output", type=Path, required=True, help="audited shared V7 build and prior observations")
    typed.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                       required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import nu8_policy_qualification as policy
    policy_gate = subcommands.add_parser(policy.GATE)
    policy_gate.set_defaults(run_component=policy.run)
    policy_gate.add_argument("--state-source", type=Path, help="parallel checkout providing ShieldedState")
    policy_gate.add_argument("--mutation-output", type=Path)
    policy_gate.add_argument("--expected-mutation-digest")
    policy_gate.add_argument("--proof-modules", type=Path)
    policy_gate.add_argument("--expected-proof-digest")
    for value in ("probe", "native", "legacy"):
        policy_gate.add_argument("--" + value, type=Path, required=True)
    policy_gate.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                             required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import v7_pq_qualification as pq
    pq_gate = subcommands.add_parser(pq.GATE)
    pq_gate.set_defaults(run_component=pq.run)
    pq_gate.add_argument("--mutation-output", type=Path, help="independently sealed PQ mutation artifacts")
    pq_gate.add_argument("--expected-mutation-digest", help="expected immutable campaign and script digest")
    for value in ("probe", "native", "upstream"):
        pq_gate.add_argument("--" + value, type=Path, required=True)
    pq_gate.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                         required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import v7_state_qualification as state
    candidate = subcommands.add_parser(state.GATE)
    candidate.set_defaults(run_component=state.run)
    for value in ("probe", "tree", "native", "fixtures"):
        candidate.add_argument("--" + value, type=Path, required=True)
    candidate.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                           required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import v7_block_qualification as block
    construction = subcommands.add_parser(block.GATE)
    construction.set_defaults(run_component=block.run)
    construction.add_argument("--probe", type=Path, required=True)
    construction.add_argument("--native", type=Path, required=True)
    construction.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                              required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import v7_legacy_qualification as legacy
    execution = subcommands.add_parser(legacy.GATE)
    execution.set_defaults(run_component=legacy.run)
    execution.add_argument("--probe", type=Path, required=True)
    execution.add_argument("--native", type=Path, required=True)
    execution.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                           required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import typed_coin_qualification as coins
    resolver = subcommands.add_parser(coins.GATE)
    resolver.set_defaults(run_component=coins.run)
    resolver.add_argument("--probe", type=Path, required=True)
    resolver.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                          required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import v7_authorization_qualification as authorization
    shielded_auth = subcommands.add_parser(authorization.GATE)
    shielded_auth.set_defaults(run_component=authorization.run)
    shielded_auth.add_argument("--probe", type=Path, required=True)
    shielded_auth.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                               required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import v7_digest_qualification as digests
    signing = subcommands.add_parser(digests.GATE)
    signing.set_defaults(run_component=digests.run)
    signing.add_argument("--probe", type=Path, required=True)
    signing.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                         required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import zip219_qualification as zip219
    policy = subcommands.add_parser(zip219.GATE)
    policy.set_defaults(run_component=zip219.run)
    policy.add_argument("--corpus", type=Path, required=True)
    policy.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                        required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import fees_qualification as fees
    accounting = subcommands.add_parser(fees.GATE)
    accounting.set_defaults(run_component=fees.run)
    accounting.add_argument("--zip219-output", type=Path, required=True)
    accounting.add_argument("--shielded-output", type=Path, required=True, help="audited shared V7 transparent probe")
    accounting.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"),
                            required=not os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256"))
    import utxo_provenance_execution
    utxo_history = subcommands.add_parser(utxo_provenance_execution.GATE)
    utxo_history.set_defaults(run_component=utxo_provenance_execution.run)
    utxo_history.add_argument("--utxo-mixed-probe", type=Path, required=True)
    utxo_history.add_argument("--note-tree-backend", type=Path, required=True)
    utxo_history.add_argument("--native-observation", type=Path, action="append", required=True)
    utxo_history.add_argument("--toolchains", required=True)
    supervisor = subcommands.add_parser("linux-supervisor")
    supervisor.set_defaults(test="measure_mainnet_stage_regressions.py", family="whole-job-supervision")
    preflight = subcommands.add_parser("mainnet-preflight-fixtures")
    preflight.set_defaults(test="mainnet_canopy_preflight_regressions.py", family="mainnet-adapter-close-fixtures")
    retention = subcommands.add_parser("historical-retention")
    retention.add_argument("--runner", type=Path, required=True)
    retention.add_argument("--worker", type=Path, required=True)
    retention.add_argument("--inputs", type=Path, required=True)
    retention.add_argument("--source-archives", type=Path, required=True)
    retention.add_argument("--canopy-adapter", type=Path, required=True)
    import historical_effective_v2_bytes
    import historical_legacy_identity
    import historical_v1_block_bytes
    import historical_v1_bytes
    import historical_v3_bytes
    import historical_v3_signature_digest
    import historical_v4_bytes
    import historical_v4_signature_digest
    import historical_v5_bytes
    import historical_v5_digests
    import historical_mixed_block_commitments
    import historical_v6_bytes
    import historical_v6_digests

    for component in (historical_v1_bytes, historical_v1_block_bytes, historical_effective_v2_bytes,
                      historical_v3_bytes, historical_v4_bytes, historical_legacy_identity,
                      historical_v3_signature_digest, historical_v4_signature_digest):
        probe = subcommands.add_parser(component.GATE)
        probe.set_defaults(run_component=component.run)
        for field in ("worker", "inputs", "source-archives"):
            probe.add_argument("--" + field, type=Path, required=True)
        if component is historical_legacy_identity:
            probe.add_argument("--sha-backend", type=Path, required=True)
            probe.add_argument("--zebra-merkle", type=Path, required=True)
        if component in (historical_v3_signature_digest, historical_v4_signature_digest):
            probe.add_argument("--blake-backend", type=Path, required=True)
        if component is historical_v3_signature_digest:
            probe.add_argument("--zebra-zip143", type=Path, required=True)
        if component is historical_v4_signature_digest:
            probe.add_argument("--zebra-zip243", type=Path, required=True)
    v5 = subcommands.add_parser(historical_v5_bytes.GATE)
    v5.set_defaults(run_component=historical_v5_bytes.run)
    v5.add_argument("--zebra-v5", type=Path, required=True)
    v5.add_argument("--sha-backend", type=Path, required=True)
    zip244 = subcommands.add_parser(historical_v5_digests.GATE)
    zip244.set_defaults(run_component=historical_v5_digests.run)
    zip244.add_argument("--zebra-zip244", type=Path, required=True)
    zip244.add_argument("--blake-backend", type=Path, required=True)
    mixed = subcommands.add_parser(historical_mixed_block_commitments.GATE)
    mixed.set_defaults(run_component=historical_mixed_block_commitments.run)
    for field in ("mixed-probe", "mixed-native", "sha-backend", "blake-backend", "note-tree-backend",
                  "pool-accounting-source", "pool-accounting-probe", "action-witness",
                  "action-primitives", "action-context-generator",
                  "inputs", "nu5-observation", "nu6-observation", "nu63-observation", "nu7-observation"):
        mixed.add_argument("--" + field, type=Path, required=True)
    v6 = subcommands.add_parser(historical_v6_bytes.GATE)
    v6.set_defaults(run_component=historical_v6_bytes.run)
    for field in ("v6-probe", "v6-native", "inputs"):
        v6.add_argument("--" + field, type=Path, required=True)
    zip229 = subcommands.add_parser(historical_v6_digests.GATE)
    zip229.set_defaults(run_component=historical_v6_digests.run)
    for field in ("zebra-zip229", "zip229-genuine", "blake-backend", "inputs"):
        zip229.add_argument("--" + field, type=Path, required=True)
    adversarial = subcommands.add_parser("historical-adversarial")
    adversarial.add_argument("--pool-reference", type=Path, required=True)
    adversarial.add_argument("--canopy-adapter", type=Path, required=True)
    adversarial.add_argument("--nu6-observation", type=Path, required=True)
    adversarial.add_argument("--nu62-observation", type=Path, required=True)
    adversarial.add_argument("--nu63-observation", type=Path, required=True)
    adversarial.add_argument("--nu7-observation", type=Path, required=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    command_arguments(parser)
    arguments = parser.parse_args()
    root = arguments.root.resolve(strict=True)
    output = arguments.output.resolve()
    if output.exists():
        raise QualificationError(f"qualification output must be fresh: {output}")
    output.mkdir(parents=True)
    cases: list[dict[str, Any]] = []
    artifacts: list[dict[str, Any]] = []
    families: dict[str, int] = {}
    partial = PartialQualification()
    failure = None
    try:
        if arguments.gate == "catalog-integrity":
            families, cases, artifacts = run_unittest_controls(root, output, gate=arguments.gate, tests=CATALOG_TESTS,
                                                                family="catalog-structural")
        elif arguments.gate == "lean-integrity":
            families, cases, artifacts = run_lean_integrity(root, output)
        elif arguments.gate == "historical-retention":
            families, cases, artifacts = run_historical_retention(root, output, arguments)
        elif arguments.gate == "historical-adversarial":
            families, cases, artifacts = run_historical_adversarial(root, output, arguments)
        elif hasattr(arguments, "run_component"):
            arguments.partial_qualification = partial
            families, cases, artifacts = arguments.run_component(root, output, arguments)
        else:
            families, cases, artifacts = run_unittest_controls(root, output, gate=arguments.gate,
                                                                tests=(arguments.test,), family=arguments.family)
    except (OSError, QualificationError, ValueError, KeyError, IndexError, TypeError,
            AssertionError, subprocess.SubprocessError) as error:
        failure = str(error)
        if partial.report is not None:
            cases, artifacts = partial.cases, partial.artifacts
        if arguments.gate == "historical-adversarial":
            for report in (output / "campaign/adversarial.json", output / "campaign/experiments/case-mismatch.json"):
                if report.is_file():
                    artifacts.append(identity(report))
    for log in sorted(output.rglob("*.log")):
        logged = identity(log)
        if logged not in artifacts:
            artifacts.append(logged)
    receipt = {"schemaVersion": 1, "gate": arguments.gate, "status": "passed" if failure is None else "failed",
               "families": families, "executions": sum(families.values()), "cases": cases, "artifacts": artifacts,
               "failure": failure}
    if failure is None and hasattr(arguments, "state_identity"):
        receipt.update(arguments.state_identity)
    if partial.execution_accounting is not None:
        receipt["executionAccounting"] = partial.execution_accounting
    if failure is not None and partial.report is not None:
        receipt["progress"] = partial.report()
    with (output / "receipt.json").open("x", encoding="utf-8") as stream:
        json.dump(receipt, stream, indent=2, sort_keys=True)
        stream.write("\n")
    if failure:
        print(f"{arguments.gate}: {failure}", file=sys.stderr)
        return 1
    units = (partial.execution_accounting["unit"] if partial.execution_accounting is not None else "executed controls")
    print(f"{arguments.gate}: {receipt['executions']} {units}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
