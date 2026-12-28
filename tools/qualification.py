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
import resource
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


SHA_TESTS = (
    "test_concrete_sha_vectors.py", "test_concrete_sha_script.py", "test_concrete_sha_history.py",
    "test_concrete_sha_gate.py", "test_sha_delivery.py",
)
CATALOG_TESTS = (
    *SHA_TESTS,
    "test_blake_mutations.py",
    "test_blake_reconsume.py",
    "test_bonsai_session.py",
    "test_bonsai_state.py",
    "test_bonsai_typed.py",
    "test_lean_header.py",
    "test_lean_diagnostics.py",
    "test_qualification_obligations.py",
    "test_public_consumer.py",
    "test_nu8_inventory.py",
    "test_nu8_selection_tree.py",
    "test_nu8_resource.py",
    "test_nu8_resource_samples.py",
    "test_nu8_resource_frames.py",
    "test_native_semantics.py",
    "test_source_inventory.py",
    "test_concrete_blake_build_artifacts.py",
    "test_sapling_sync_audit.py",
    "test_branch_reference.py",
    "mutation_module_closure_controls.py",
    "v7_module_units_controls.py",
    "test_shielded_witness_history.py",
    "test_lifecycle_controls.py",
    "test_lifecycle_audit.py",
    "test_lifecycle_actors.py",
    "test_shielded_witness_reference.py",
    "test_shielded_witness_controls.py",
    "test_sinsemilla_readers.py",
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
    "compiler simplification",
    "executable import from registered specification",
    "registered source predicate alias through acceptPrepared",
    "primitive-to-composed-validation through intermediate",
    "offline effective-policy drift",
    "modeled upgrade missing from projection",
    "unmapped Lean upgrade identity",
}

MANDATORY_CASES = {
    'test_blake_mutations.py': {
        'MutationControls.test_selected_expectations_and_witnesses',
        'MutationControls.test_raw_stages_and_coupled_results',
        'MutationControls.test_strict_json',
    },
    'test_blake_reconsume.py': {
        'RetainedRoles.test_receipt_paths_are_labels_not_executables',
        'RetainedRoles.test_recovery_outcome_is_typed_and_pinned',
    },
    'test_bonsai_session.py': {
        'Sessions.test_healthy_exact_capture_and_one_shot',
        'Sessions.test_exchange',
        'Sessions.test_failures',
        'Sessions.test_capture_surplus_and_partial_on_failure',
        'Sessions.test_limits_and_stalled_write',
        'Sessions.test_large_valid_frame',
        'Sessions.test_total_deadline_includes_caller_work',
        'Sessions.test_cancellation_and_closed_input',
        'Sessions.test_group_cleanup_on_schema_failure',
        'Sessions.test_group_cleanup_after_leader_exit',
    },
    'test_bonsai_state.py': {
        'StateControls.test_strict_json',
        'StateControls.test_typed_observation_and_unknown_fields',
        'StateControls.test_receipt_nonce_and_all_fields',
        'StateControls.test_native_diagnostic_contract',
        'StateControls.test_event_boolean',
        'StateControls.test_framing',
        'StateControls.test_elapsed_domain',
        'StateControls.test_initial_schema',
    },
    'test_bonsai_typed.py': {
        'TypedBonsai.test_live_boolean_responses',
        'TypedBonsai.test_record_nested_types_and_shape',
        'TypedBonsai.test_live_framing_and_duplicates',
        'TypedBonsai.test_vm_stream_exchange_and_extra_frame',
        'TypedBonsai.test_retained_concrete_poison',
        'TypedBonsai.test_retained_vm_poison',
    },
    "test_concrete_sha_vectors.py": {
        "EvidenceControls.test_reference_and_controls",
        "EvidenceControls.test_coupled_wrong_digest_is_not_accepted",
        "EvidenceControls.test_wrong_double_and_length_are_not_accepted",
        "EvidenceControls.test_untruthful_correct_echo_cannot_be_silently_accepted",
        "EvidenceControls.test_missing_and_substituted_evidence_rejected",
        "EvidenceControls.test_absolute_lake_without_global_lean",
        "EvidenceControls.test_shadowed_lean_does_not_supply_report",
        "EvidenceControls.test_wrong_selected_identity",
        "EvidenceControls.test_resealed_compiler_mismatch",
    },
    "test_concrete_sha_script.py": {
        "LocalOpcodeControls.test_direct_corpus_source_digest_and_result",
        "LocalOpcodeControls.test_local_positive_and_missing_work",
        "LocalOpcodeControls.test_wrong_source_and_digest_rejected",
        "LocalOpcodeControls.test_substituted_schedule_and_reference_rejected",
        "LocalOpcodeControls.test_provider_trap_and_failed_probe",
        "LocalOpcodeControls.test_provider_substitution_rejected",
    },
    "test_concrete_sha_history.py": {
        "HistoryReaderControls.test_promised_families_and_explicit_absences",
        "HistoryReaderControls.test_sha1_only_missing_and_substituted_families_rejected",
        "HistoryReaderControls.test_signing_is_not_direct_opcode_coverage",
        "HistoryReaderControls.test_sha_batch_digest_and_input_association",
        "HistoryReaderControls.test_script_digest_input_and_provider_selection",
        "HistoryReaderControls.test_timing_classification_and_interval_controls",
    },
    "test_concrete_sha_gate.py": {
        "GateControls.test_missing_required_work",
        "GateControls.test_zero_exit_is_not_execution",
        "GateControls.test_missing_family_and_same_count_substitution",
        "GateControls.test_missing_runtime_path_or_private_claim",
    },
    "test_sha_delivery.py": {
        "ShaDeliveryTests.test_complete_distribution_and_separate_preflight",
        "ShaDeliveryTests.test_missing_index_and_wrong_expected",
        "ShaDeliveryTests.test_missing_or_substituted_archive",
        "ShaDeliveryTests.test_wrong_scope_and_revision_in_archive",
        "ShaDeliveryTests.test_missing_and_extra_members",
        "ShaDeliveryTests.test_reader_and_checkout_binding",
        "ShaDeliveryTests.test_substituted_archived_reader_and_incomplete_index",
        "ShaDeliveryTests.test_issue_external_paths_and_reject_wrong_revision",
    },
    "observation_controls.py": {
        'ObservationControls.test_zero_native_work_and_missing_native_prerequisite_are_not_success',
        'ObservationControls.test_full_report_cannot_suppress_a_selected_scenario',
        'ObservationControls.test_missing_mandatory_gate_is_blocked_even_without_native_history_change',
        'ObservationControls.test_nu8_summary_rejects_case_deletion_and_same_count_duplication',
        'ObservationControls.test_nu8_summary_rejects_absent_required_lane',
        'ObservationControls.test_original_identity_is_checked_not_rebound',
        'ObservationControls.test_zip143_comparison_controls_reject_isolated_changes',
        'ObservationControls.test_zip143_controls_fail_if_returned_digest_is_not_compared',
        'PortableZip143Coverage.test_portable_modes_cannot_be_removed_or_relabeled',
        'PortableZip143Coverage.test_portable_single_must_have_a_real_selected_output',
        'PortableZip143Coverage.test_portable_boundary_checks_length_not_labels_or_row_count',
    },
    'test_nu8_inventory.py': {
        'InventoryControls.test_reviewed_inventory',
        'InventoryControls.test_comments_and_whitespace',
        'InventoryControls.test_omission',
        'InventoryControls.test_equal_count_substitution',
        'InventoryControls.test_equal_count_duplicate',
        'InventoryControls.test_commented_out_import',
        'InventoryControls.test_string_only_import_and_command_body',
        'InventoryControls.test_unauthorized_import_phases',
        'InventoryControls.test_malformed_header',
        'InventoryControls.test_missing_or_duplicate_lake_target',
        'InventoryControls.test_lake_library_must_bind_reviewed_source',
        'InventoryControls.test_parser_ignores_ambient_modules_and_path',
        'InventoryControls.test_missing_source',
        'InventoryControls.test_experimental_target_is_not_default',
    },
    'test_nu8_resource_frames.py': {
        'TransportWidths.test_exact_unicode_escapes_hex_and_numeric_widths',
        'TransportWidths.test_lowered_boundaries_and_last_item',
        'TransportWidths.test_repeated_full_backing_and_site_association',
        'TransportWidths.test_attempt_retention_and_source_item_guard',
        'TransportWidths.test_staged_old_messages_bind_each_trial',
        'TransportWidths.test_commands_exclude_lf_and_publication_is_separate',
    },
    'test_nu8_resource_samples.py': {
        'SampleControls.test_byte_units',
        'SampleControls.test_duplicate_identity',
        'SampleControls.test_foreign_case_and_repetition',
        'SampleControls.test_incomplete_or_unsealed_transcript',
        'SampleControls.test_invalid_measurements',
        'SampleControls.test_missing_repetition',
        'SampleControls.test_stored_summary',
        'SampleControls.test_swapped_prefix',
    },
    'test_nu8_resource.py': {
        'CostControls.test_padding_and_distinct_second_hash',
        'CostControls.test_signature_widths_and_no_interval_reuse',
        'CostControls.test_failed_counter_and_successful_bonsai',
        'CostControls.test_batch_and_output_volume',
        'CostControls.test_child_pipes_absent_and_undercounted',
        'CostControls.test_equal_timings_require_distinct_sessions',
        'CostControls.test_total_covers_serial_intervals_including_shutdown',
        'CostControls.test_no_candidate_budget_or_partial_publication',
    },
    'test_nu8_selection_tree.py': {
        'TreeSupervisorTests.test_persistent_session_and_clean_shutdown',
        'TreeSupervisorTests.test_malformed_reply_passes_unchanged_and_shutdown_is_silent',
        'TreeSupervisorTests.test_reply_limits_and_protocol_violations',
        'TreeSupervisorTests.test_timeouts_and_refusal',
        'TreeSupervisorTests.test_request_bound_and_eof',
        'TreeSupervisorTests.test_cleanup_failure_cannot_emit_success_or_control_line',
        'TreeSupervisorTests.test_termination_retires_provider_without_spoofing_a_result',
        'TreeSupervisorTests.test_shutdown_kills_provider_descendants',
        'TreeSupervisorTests.test_arbitrary_provider_arguments',
        'TreeSupervisorTests.test_partial_write_is_bounded_by_dispatch_deadline',
        'TreeSupervisorTests.test_fixture_cleans_up_after_never_ready_failure',
        'TreeSupervisorTests.test_fixture_cleans_up_after_ready_assertion_failure',
        'TreeSupervisorTests.test_fixture_cleans_up_after_communicate_timeout',
        'TreeSupervisorTests.test_fixture_retires_group_after_supervisor_exit',
        'TreeSupervisorTests.test_cleanup_wait_failure_is_fail_stop',
        'TreeSupervisorTests.test_provider_stderr_is_inherited',
        'TreeSupervisorTests.test_failed_launch_reports_transport',
    },
    'test_nu8_selection_lifecycle.py': {
        'LeanLifecycle.test_idle_lean_sapling_and_action',
        'LeanLifecycle.test_idle_lean_requires_exact_retirement',
        'LeanLifecycle.test_completed_launcher_does_not_disown_detached_peer',
    },
    'test_public_consumer.py': {
        'BoundaryControls.test_isolated_negative_references_ignore_wording',
        'BoundaryControls.test_experimental_boundary_requires_third_negative',
        'BoundaryControls.test_unrelated_diagnostic_cannot_pass',
        'BoundaryControls.test_success_or_multiple_errors_cannot_pass',
        'BoundaryControls.test_failed_positive_import_is_not_a_negative_success',
        'BoundaryControls.test_import_closure_rejects_second_import',
        'BoundaryControls.test_import_closure_rejects_transitive_test_module',
        'BoundaryControls.test_header_variants_reject_forbidden_edges',
        'BoundaryControls.test_deep_forbidden_edge_and_comment_handling',
        'BoundaryControls.test_missing_and_unsupported_sources_fail',
        'BoundaryControls.test_nu8_pedersen_proof_client_is_explicit',
        'BoundaryControls.test_equihash_publication_requires_its_explicit_ordinary_bridge',
        'BoundaryControls.test_resolver_checks_each_transitive_edge_and_hash',
        'BoundaryControls.test_resolver_refuses_changed_source',
        'BoundaryControls.test_git_pin_must_be_full_commit',
        'BoundaryControls.test_git_pin_checks_raw_source_despite_clean_status',
        'BoundaryControls.test_provisioning_rejects_hidden_source_in_origin_and_existing_stage',
    },
    'test_lean_json_transport.py': {
        'Transport.test_worker_malformed_frame_never_dispatches_close',
        'Transport.test_profile_nested_key',
        'Transport.test_probe_nested_key',
    },
    'test_native_semantics.py': {
        'SourceLocatorControls.test_refactors_preserve_locator_but_change_identity',
        'SourceLocatorControls.test_comment_or_string_cannot_supply_a_locator',
        'SourceLocatorControls.test_missing_operation_is_not_a_locator',
        'SourceLocatorControls.test_locator_does_not_claim_argument_binding',
        'SourceLocatorControls.test_real_projection_adapter_refactors',
        'SourceLocatorControls.test_trace_outcomes_are_not_interchangeable',
        'SourceLocatorControls.test_unmatched_and_ambiguous_edits_are_invalid',
        'SourceLocatorControls.test_refactor_evidence_rejects_omission_and_substitution',
        'SourceLocatorControls.test_toml_comments_and_quoted_hash',
        'SourceLocatorControls.test_rust_attribute_is_not_a_comment',
    },
    'test_source_inventory.py': {
        'SourceInventoryControls.test_clean_export_relocates_and_preserves_membership_and_mode',
        'SourceInventoryControls.test_unregistered_and_hidden_lean_are_rejected',
        'SourceInventoryControls.test_symlink_sources_rejected',
        'SourceInventoryControls.test_external_gitlink_and_materialized_tracked_link',
        'SourceInventoryControls.test_archive_rejects_symlink_and_unexpected_member',
        'SourceInventoryControls.test_external_inventory_and_bytes_are_required',
        'SourceInventoryControls.test_legacy_contract_and_explicit_inventory',
        'SourceInventoryControls.test_hash_locked_vendor_and_scoped_legacy_source',
        'SourceInventoryControls.test_competing_compiled_and_retired_lean_owners',
        'SourceInventoryControls.test_selected_modules_rejects_foreign_lake_dependencies',
        'SourceInventoryControls.test_build_order_and_metadata_survive_export',
        'SourceInventoryControls.test_source_substitution_and_selected_inputs_invalidate',
        'SourceInventoryControls.test_untracked_semantic_files_cannot_disappear_in_export',
        'SourceInventoryControls.test_original_policy_is_explicit_and_never_a_fallback',
        'SourceInventoryControls.test_linux_and_standalone_sapling_require_distinct_source_policies',
        'SourceInventoryControls.test_generated_manifest_cannot_select_another_package',
        'SourceInventoryControls.test_gzip_and_xz_transport',
    },
    'upgrade_identity_lean_controls.py': {
        'UpgradeIdentityLeanControls.test_actual_lean_exports_unchanged_projection',
        'UpgradeIdentityLeanControls.test_actual_lean_rejects_missing_modeled_identity',
        'UpgradeIdentityLeanControls.test_actual_lean_rejects_unmapped_future_constructor',
        'UpgradeIdentityLeanControls.test_unrelated_source_failures_are_invalid',
        'UpgradeIdentityLeanControls.test_compiler_and_output_failures_are_invalid',
    },
    "test_qualification_obligations.py": {
        'QualificationObligations.test_unittest_identity_inventory', 'QualificationObligations.test_missing_or_duplicate_identity_refused',
        'QualificationObligations.test_zero_work_and_skips_refused', 'QualificationObligations.test_unittest_runner_records_real_work',
        'QualificationObligations.test_equal_count_class_substitution_refused_before_execution',
        'QualificationObligations.test_assessment_uses_registered_gate',
    },
    "test_work_qualification.py": {
        'WorkQualification.test_invalid_target_cannot_score', 'WorkQualification.test_changed_coin_same_key', 'WorkQualification.test_equal_work_uses_first_leaf',
        'WorkQualification.test_missing_eligible_candidate', 'WorkQualification.test_stale_ticket_retains_original',
    },
    "test_work_reference.py": {
        'WorkReferenceTests.test_compact_boundaries', 'WorkReferenceTests.test_full_path_totals_and_order',
        'WorkReferenceTests.test_header_framing', 'WorkReferenceTests.test_detached_exact_recheck',
    },
    "test_work_delivery.py": {
        'DeliveryTest.test_roundtrip_inventory_and_modes', 'DeliveryTest.test_multiple_independently_hashed_parts',
        'DeliveryTest.test_external_inventory_must_match_distribution', 'DeliveryTest.test_missing_sidecars_are_incomplete',
        'DeliveryTest.test_reject_substituted_index_or_archive', 'DeliveryTest.test_reject_traversal_links_and_modes_even_if_outer_hash_updated',
        'DeliveryTest.test_reject_unexpected_binary_archive_and_symlink', 'DeliveryTest.test_limit_is_actual_compressed_size_and_cleans_failure',
        'DeliveryTest.test_destination_must_be_new_and_outside_campaign',
    },
    "test_seed_distribution.py": {
        'SeedDistributionTests.test_pinned_source_restores_only_executable_marker',
        'SeedDistributionTests.test_changed_executable_rejected_by_source_checker',
        'SeedDistributionTests.test_missing_protocol_member_rejected_by_inventory',
        'SeedDistributionTests.test_same_size_protocol_substitution_rejected_by_digest',
        'SeedDistributionTests.test_replaced_source_manifest_rejected_by_pin',
        'SeedDistributionTests.test_upstream_rejects_unsafe_or_colliding_members',
    },
    "test_seed_evidence.py": {
        'SeedEvidenceTests.test_missing_and_substituted_obligations_are_refused',
        'SeedEvidenceTests.test_complete_module_groups_refuse_missing_and_extra_members',
        'SeedEvidenceTests.test_resealed_audit_omission_is_refused',
    },
    "test_seed_histories.py": {
        'SeedHistoryTests.test_independent_fee_losses', 'SeedHistoryTests.test_checkpoint_boundaries',
        'SeedHistoryTests.test_occurrence_association_refusals', 'SeedHistoryTests.test_research_profile_identity',
        'SeedHistoryTests.test_inclusive_genesis_is_not_literal_configured_issuance',
    },
    "test_branch_reference.py": {
        'BranchReferenceTests.test_extensional_maps_and_duplicate_keys', 'BranchReferenceTests.test_inverse_before_images_and_absent_vs_null',
        'BranchReferenceTests.test_association_and_malformed_edits_refuse_without_publication',
        'BranchReferenceTests.test_failed_switch_progress_never_publishes_and_recovers', 'BranchReferenceTests.test_aba_and_records_from_same_height_other_fork',
        'BranchReferenceTests.test_seeded_supplied_controls', 'BranchReferenceTests.test_non_mutating_forward_and_comparison',
    },
    "test_shielded_witness_history.py": {
        "PublishedStateTests.test_failed_switch_frontier_and_activation",
        "PublishedStateTests.test_historical_anchor_preservation_and_branch_exclusion",
        "PublishedStateTests.test_nullifier_values_and_snapshot_pages",
        "PublishedStateTests.test_activation_cut_and_unavailable_state",
    },
    "test_lifecycle_controls.py": {
        "LifecycleControls.test_ordered_waiver_and_spend",
        "LifecycleControls.test_same_total_cannot_select_another_row",
        "LifecycleControls.test_mutating_both_readbacks_still_requires_original",
        "LifecycleControls.test_bundle_once_and_owning_coordinate",
        "LifecycleControls.test_revision_and_pool_boundaries",
        "NativeResults.test_result_only_at_install_observer_and_restoration",
        "NativeResults.test_missing_and_conflicting_sdk_evidence",
        "NativeResults.test_null_is_totalized_only_against_zero",
        "NativeResults.test_echo_is_separate_from_result",
    },
    "test_lifecycle_audit.py": {
        "LifecycleAudit.test_unchanged_rooted_receipt",
        "LifecycleAudit.test_empty_proof_graph",
        "LifecycleAudit.test_root_missing_from_its_recorded_closure",
        "LifecycleAudit.test_missing_owned_root",
        "LifecycleAudit.test_omitted_reachable_proof_dependency_cannot_be_treated_as_external",
        "LifecycleAudit.test_omitted_reachable_ordinary_dependency",
        "LifecycleAudit.test_reported_union_is_not_a_substitute_for_each_rooted_closure",
        "LifecycleAudit.test_owned_inventory_cannot_contain_an_unreachable_node",
        "LifecycleAudit.test_claim_premises_and_owned_statement_dependencies",
        "LifecycleAudit.test_conflicting_endpoint_proof_identifiers",
        "LifecycleAudit.test_non_theorem_cannot_report_proof_uses",
        "LifecycleAudit.test_selected_metadata_and_focused_owner",
        "LifecycleAudit.test_missing_or_extra_compiler_substitution",
        "LifecycleAudit.test_corrupted_compiler_substitution",
        "LifecycleAudit.test_even_matching_compiler_receipt_requires_selected_forward_and_reverse_mapping",
        "LifecycleAudit.test_omitted_native_implementation_still_needs_selected_metadata",
        "LifecycleAudit.test_selected_axiom_allowance_cannot_admit_a_native_certificate",
    },
    "test_lifecycle_actors.py": {
        "LifecycleActors.test_detached_and_relocated_capture",
        "LifecycleActors.test_executable_descriptor_swap",
        "LifecycleActors.test_hash_swap_preserves_command_slots_but_not_role_identities",
        "LifecycleActors.test_child_slots_cannot_swap",
        "LifecycleActors.test_child_slot_matches_full_run_path",
        "LifecycleActors.test_native_tap_must_select_same_child_as_native_command",
        "LifecycleActors.test_branch_wrapper_must_match_invocation",
        "LifecycleActors.test_tap_output_must_match_invocation",
        "LifecycleActors.test_missing_and_conflicting_identity_records",
        "LifecycleActors.test_digest_for_another_path_does_not_replace_missing_role",
        "LifecycleActors.test_recorded_build_directory_must_match_command",
        "LifecycleActors.test_missing_build_record",
    },
    "test_shielded_witness_reference.py": {
        "WitnessReferenceTests.test_accepts_era_actor_handoffs",
        "WitnessReferenceTests.test_rejects_actor_inventory_and_pins",
        "WitnessReferenceTests.test_rejects_component_inventory_and_hashes",
        "WitnessReferenceTests.test_rejects_identity_and_summary_mismatches",
        "WitnessReferenceTests.test_rejects_count_and_completion_mismatches",
    },
    "test_shielded_witness_controls.py": {
        "ShieldedWitnessControls.test_correct_driver_evidence",
        "ShieldedWitnessControls.test_missing_observations",
        "ShieldedWitnessControls.test_empty_observations",
        "ShieldedWitnessControls.test_truncated_observations",
        "ShieldedWitnessControls.test_substituted_observation",
        "ShieldedWitnessControls.test_wrong_observation",
        "ShieldedWitnessControls.test_missing_compression_trace",
        "ShieldedWitnessControls.test_corrupt_compression_trace",
        "ShieldedWitnessControls.test_incomplete_compression_trace",
        "ShieldedWitnessControls.test_failed_driver_cannot_pass",
    },
    "test_sinsemilla_readers.py": {
        'FrontierReader.test_empty_batches_in_both_pools', 'FrontierReader.test_single_engine_substitution',
        'FrontierReader.test_repeated_request_across_pools',
        'ProducerReader.test_relocated_invocations', 'ProducerReader.test_native_selection',
        'ProducerReader.test_pinned_observations', 'ProducerReader.test_lean_invocations',
        'ProducerReader.test_vector_architecture',
    },
    "test_lean_diagnostics.py": {
        "DiagnosticControls.test_public_exception_requires_the_named_declaration_and_binding",
        "DiagnosticControls.test_deprecated_import_exception_does_not_allow_an_ordinary_import",
        "DiagnosticControls.test_same_count_diagnostic_from_a_different_occurrence_does_not_match",
        "DiagnosticControls.test_stale_notification_cannot_poison_or_satisfy_version_two",
    },
    "test_lean_header.py": {
        'HeaderControls.test_compiler_modifiers_and_command_boundary', 'HeaderControls.test_keep_declaration_modifiers',
        'HeaderControls.test_invalid_or_unsupported_header_blocks_experiment', 'HeaderControls.test_legacy_fixture_cannot_be_mistaken_for_module',
    },
    "test_concrete_blake_build_artifacts.py": {
        'ArtifactInventoryTests.test_role_coverage_and_no_raw_trace_in_group', 'ArtifactInventoryTests.test_missing_and_substituted_companions',
        'ArtifactInventoryTests.test_detached_receipt_binds_roles_source_and_toolchain',
        'ArtifactInventoryTests.test_export_environment_rejects_inherited_import_roots',
        'ArtifactInventoryTests.test_legacy_or_synthetic_build_cannot_replace_a_fresh_module', 'ArtifactInventoryTests.test_foreign_module',
    },
    "test_sapling_sync_audit.py": {
        'AuditControls.test_source_built_archive_and_relocated_readback', 'AuditControls.test_missing_companions',
        'AuditControls.test_wrong_source_toolchain_or_failed_build', 'AuditControls.test_other_build_group_with_resealed_inventory',
        'AuditControls.test_foreign_audit_result_and_synthetic_trace',
    },
    "mutation_module_closure_controls.py": {
        'ArtifactControls.test_compiled_terminal_requires_all_roles',
        'SysrootControls.test_companion_identity_and_foreign_link',
        'HeaderGraphControls.test_private_and_meta_edges_rebuild_consumers', 'HeaderGraphControls.test_foreign_root_rejected',
        'ArtifactControls.test_embedded_profile_is_bound_to_compiled_closure',
        'ArtifactControls.test_substituted_or_missing_companions', 'ArtifactControls.test_retained_role_substitution',
        'ArtifactControls.test_missing_retained_companion', 'ArtifactControls.test_stale_invalidated_and_live_substitution',
        'ArtifactControls.test_unselected_live_sources_and_companions', 'ArtifactControls.test_indirect_and_multiple_live_roots',
        'ArtifactControls.test_changed_source_cannot_add_foreign_import',
        'ArtifactControls.test_pristine_extra_rejected_before_copy',
        'ArtifactControls.test_retention_rejects_live_extras_and_partial_selections',
        'ArtifactControls.test_rebuilt_selection_and_source_only_terminal',
        'ArtifactControls.test_retention_rechecks_unrebuilt_roles_and_sources',
    },
    "v7_module_units_controls.py": {
        'CompositionControls.test_header_and_sections_are_preserved', 'CompositionControls.test_missing_or_late_owner_is_not_imported_from_cache',
        'CompositionControls.test_legacy_owner_is_not_a_module_experiment', 'CompositionControls.test_phase_only_local_dependency_is_rejected',
        'CompositionControls.test_unclosed_namespace_rejected', 'CompositionControls.test_imported_or_omitted_equivalence_is_rejected',
    },
    "contract_integrity_regressions.py": {
        'ElaboratedIntegrityContractRegression.test_compact_selection_preserves_semantics_and_independent_rows',
        'ElaboratedIntegrityContractRegression.test_compact_selection_rejects_ambiguous_or_unbound_metadata',
        'ElaboratedIntegrityContractRegression.test_compact_selection_authenticates_metadata_and_exact_import_edges',
        'ElaboratedIntegrityContractRegression.test_definition_body_change_changes_transitive_semantic_digest',
        'ElaboratedIntegrityContractRegression.test_extra_implicit_premise_changes_claim_statement',
        'ElaboratedIntegrityContractRegression.test_rule_and_its_scenario_cannot_disappear_from_selected_contract',
        'ElaboratedIntegrityContractRegression.test_real_forbidden_import_path_is_rejected',
        'ElaboratedIntegrityContractRegression.test_local_tree_workers_cannot_bypass_their_proved_entry_points',
        'ElaboratedIntegrityContractRegression.test_recovery_proofs_must_enter_through_the_local_validation_api',
        'ElaboratedIntegrityContractRegression.test_ironwood_certificate_trust_is_exact_and_owned',
        'ElaboratedIntegrityContractRegression.test_registered_owner_is_checked_even_without_a_spec_suffix',
        'ElaboratedIntegrityContractRegression.test_module_public_reachability_does_not_hide_private_meta_dependencies',
        'ElaboratedIntegrityContractRegression.test_module_labels_and_public_metadata_cannot_be_omitted',
        'ElaboratedIntegrityContractRegression.test_missing_private_theorem_body_is_incomplete',
        'ElaboratedIntegrityContractRegression.test_source_header_disagrees_with_compiled_imports',
        'ElaboratedIntegrityContractRegression.test_locked_external_bridge_does_not_hide_forbidden_imports',
        'ElaboratedIntegrityContractRegression.test_public_body_exposure_and_phase_are_contract_evidence',
        'ElaboratedIntegrityContractRegression.test_scope_rejects_nonexistent_lean_operation_owner',
        'ElaboratedIntegrityContractRegression.test_privileged_export_cannot_supply_a_hidden_or_meta_only_claim',
        'ElaboratedIntegrityContractRegression.test_wrong_claim_premise_is_not_a_catalog_label_change',
        'ElaboratedIntegrityContractRegression.test_role_cannot_relabel_an_endpoint_absent_from_the_elaborated_statement',
        'ElaboratedIntegrityContractRegression.test_optional_configuration_inputs_are_bound_and_reported',
    },
    "fees_reference_controls.py": {
        'ReferenceControls.test_present_zero_bundle', 'ReferenceControls.test_legacy_modes', 'ReferenceControls.test_transport_boundaries', 'ReferenceControls.test_funding_priority',
        'ReferenceControls.test_dropped_no_spends', 'ReferenceControls.test_relaxed_nested_objects', 'ReferenceControls.test_conflated_funding_stage',
        'ReferenceControls.test_transparent_sequence', 'ReferenceControls.test_transparent_projection', 'ReferenceControls.test_transparent_refusal_and_recovery',
    },
    "zip219_reference_controls.py": {
        'ReferenceControls.test_inventory_and_frozen_expectations', 'ReferenceControls.test_context_and_priority',
        'ReferenceControls.test_source_and_decision_distinctions', 'ReferenceControls.test_ordered_amount_and_full_coverage', 'ReferenceControls.test_late_rejection',
    },
    "zip219_runner_controls.py": {
        'Zip219Runner.test_complete_evidence', 'Zip219Runner.test_case_omissions_and_replacements', 'Zip219Runner.test_repaired_source_substitutions',
        'Zip219Runner.test_guard_omissions', 'Zip219Runner.test_mandatory_mutations', 'Zip219Runner.test_ordinary_execution_binding',
        'Zip219Runner.test_wrong_proof_or_probe',
    },
    "v7_transparent_reference_controls.py": {
        'V7TransparentReferenceControls.test_literal_absent_and_output', 'V7TransparentReferenceControls.test_literal_input_and_metadata', 'V7TransparentReferenceControls.test_literal_failures',
        'V7TransparentReferenceControls.test_original_binding_and_composition', 'V7TransparentReferenceControls.test_pq_raw_and_local_checks',
        'V7TransparentReferenceControls.test_serializer_and_strict_comparison', 'V7TransparentReferenceControls.test_prefix_is_outer_only_and_auth_order_is_visible',
        'V7TransparentReferenceControls.test_inventory_is_ordered_and_frozen',
    },
    "v7_transparent_runner_controls.py": {
        'TransparentRunner.test_acquired_evidence', 'TransparentRunner.test_inventory_substitution', 'TransparentRunner.test_wrong_owner_or_status',
        'TransparentRunner.test_source_probe_or_receipt_substitution', 'TransparentRunner.test_mutation_coverage_and_stage',
        'TransparentRunner.test_source_and_coupled_challenges',
    },
    "v7_shielded_reference_controls.py": {
        'V7ShieldedReferenceControls.test_literal_empty_and_reconstruction', 'V7ShieldedReferenceControls.test_literal_failures_and_positive_companions',
        'V7ShieldedReferenceControls.test_source_identity_and_fields', 'V7ShieldedReferenceControls.test_strict_comparator_and_owner_poison',
        'V7ShieldedReferenceControls.test_inventory_and_generated_distributions', 'V7ShieldedReferenceControls.test_compact_boundaries_and_opaque',
        'V7ShieldedReferenceControls.test_expanded_nested_and_pair_controls', 'V7ShieldedReferenceControls.test_encoding_uses_materialized_fields',
        'V7ShieldedReferenceControls.test_frozen_boundary_inventory', 'V7ShieldedReferenceControls.test_proof_length_transition', 'V7ShieldedReferenceControls.test_output_action_count_transition',
    },
    "v7_shielded_runner_controls.py": {
        'ShieldedRunner.test_original_evidence', 'ShieldedRunner.test_missing_or_replaced_case', 'ShieldedRunner.test_missing_or_replaced_mutation',
        'ShieldedRunner.test_stage_and_control_substitution', 'ShieldedRunner.test_changed_probe_or_audit', 'ShieldedRunner.test_role_and_owner_repair',
        'ShieldedRunner.test_boundary_obligations',
        'ShieldedRunner.test_local_proof_omission', 'ShieldedRunner.test_local_proof_binding',
    },
    "v7_reference_controls.py": {
        'V7ReferenceControls.test_inventory_and_comparator_poisons', 'V7ReferenceControls.test_literal_empty_and_missing_final_count',
        'V7ReferenceControls.test_independent_bytes_writer_and_full_width', 'V7ReferenceControls.test_weakened_reference_is_rejected',
        'V7ReferenceControls.test_stale_reference_pin_is_rejected', 'V7ReferenceControls.test_substituted_observation_is_rejected',
        'V7ReferenceControls.test_request_substitution_is_rejected', 'V7ReferenceControls.test_nested_payload_and_altered_prefix_boundaries',
        'V7ReferenceControls.test_literal_positions_and_budget_edges', 'V7ReferenceControls.test_producer_cannot_erase_required_witnesses',
    },
    "v7_runner_controls.py": {
        'V7RunnerControls.test_intact_handoff', 'V7RunnerControls.test_every_omission_and_singleton', 'V7RunnerControls.test_duplicate_and_substituted_faults',
        'V7RunnerControls.test_wrong_witness_control_or_classification', 'V7RunnerControls.test_wrong_stage_and_missing_equivalences',
        'V7RunnerControls.test_missing_or_unrelated_audit', 'V7RunnerControls.test_missing_build_or_downstream', 'V7RunnerControls.test_changed_probe',
        'V7RunnerControls.test_changed_shared_dependency_or_contract', 'V7RunnerControls.test_inconsistent_tool_selections',
        'V7RunnerControls.test_local_proof_omission', 'V7RunnerControls.test_local_proof_binding',
    },
    "sapling_provenance_evidence_controls.py": {
        'SnapshotControls.test_original_observations', 'SnapshotControls.test_compact_correspondence', 'SnapshotControls.test_page_protocol', 'SnapshotControls.test_empty_and_carry',
        'SnapshotControls.test_failed_publication', 'SnapshotControls.test_retry_and_successor', 'SnapshotControls.test_installed_inventory', 'SnapshotControls.test_parent_balance',
    },
    "sapling_tree_evidence_controls.py": {
        'EvidenceControls.test_unmodified_detached_inputs', 'EvidenceControls.test_refusal_retries', 'EvidenceControls.test_late_root_prefixes',
        'EvidenceControls.test_retry_after_preflight_does_not_skip_a_job', 'EvidenceControls.test_wire_retry_job',
        'EvidenceControls.test_retry_message_and_child', 'EvidenceControls.test_no_dependent_work_after_failure',
        'EvidenceControls.test_frozen_compression_nodes', 'EvidenceControls.test_metadata_only_current_stage',
        'EvidenceControls.test_missing_and_foreign_authority', 'EvidenceControls.test_payload_substitution_under_unchanged_jobs',
        'EvidenceControls.test_launch_omissions_and_substitutions',
    },
    "test_sapling_tree_reference.py": {
        'SaplingTreeReference.test_compression_boundaries', 'SaplingTreeReference.test_independent_interval_order_and_batch',
        'SaplingTreeReference.test_reader_writer_distinction', 'SaplingTreeReference.test_inventory_and_compression_controls',
        'SaplingTreeReference.test_schedule_rejects_relabelled_round', 'SaplingTreeReference.test_supplied_capacity_and_empty_append',
    },
    "test_sapling_tree_vectors.py": {
        'SaplingTreeVectorsTest.test_fixed_vectors_accept_matching_queries', 'SaplingTreeVectorsTest.test_distinct_canonical_substitutions_fail',
        'SaplingTreeVectorsTest.test_request_binding', 'SaplingTreeVectorsTest.test_six_bit_level_and_high_child_bits',
    },
    "test_sapling_tree_mutations.py": {
        'SaplingTreeMutationEvidence.test_launch_provenance_rejects_corruption', 'SaplingTreeMutationEvidence.test_exact_inventory_rejects_missing_and_equal_count_substitution',
        'SaplingTreeMutationEvidence.test_frozen_parameter_expectations_distinguish_mutations', 'SaplingTreeMutationEvidence.test_resealed_unrelated_patch_is_rejected',
        'SaplingTreeMutationEvidence.test_evidence_reader_rejects_changed_or_escaping_file',
    },
    "sapling_tree_genuine.py": {
        'SaplingGenuineControls.test_exact_packing_and_source_context', 'SaplingGenuineControls.test_missing_and_foreign_reply', 'SaplingGenuineControls.test_same_root_wrong_frontier_control',
    },
    "blake2b256_evidence_controls.py": {
        'Blake2b256Evidence.test_retained_results', 'Blake2b256Evidence.test_matching_wrong_answers', 'Blake2b256Evidence.test_consistent_campaign_forgery',
        'Blake2b256Evidence.test_work_inventory', 'Blake2b256Evidence.test_malformed_rows', 'Blake2b256Evidence.test_answers_and_status', 'Blake2b256Evidence.test_host_authority',
    },
    "test_sapling_recovery.py": {
        'RecoveryControls.test_frozen_model_vector', 'RecoveryControls.test_reencrypted_semantic_controls',
        'RecoveryControls.test_invalid_diversifier_after_decryption', 'RecoveryControls.test_unsigned_and_wire_authentication',
        'RecoveryControls.test_non_prime_subgroup_point', 'RecoveryControls.test_genuine_source_vector', 'RecoveryControls.test_source_selection',
        'RecoveryControls.test_aead_exact_plaintext_sizes', 'RecoveryControls.test_model_only_wrong_plaintext_widths',
    },
    "test_sapling_recovery_gate.py": {
        'SaplingGateTests.test_evidence_substitution', 'SaplingGateTests.test_trace_association',
        'SaplingGateTests.test_missing_source_response_and_private_artifacts',
        'SaplingGateTests.test_untruthful_primitive', 'SaplingGateTests.test_missing_work', 'SaplingGateTests.test_exact_transport_inventory',
    },
    "test_sapling_recovery_transport.py": {
        'TransportControls.test_pinned_only_and_source_projection', 'TransportControls.test_mismatch_and_wrong_scope_are_not_repaired',
        'TransportControls.test_fresh_trace_and_projection_are_authenticated',
    },
    "test_sapling_recovery_native.py": {
        'NativeReceiptTests.test_exact_native_receipt', 'NativeReceiptTests.test_missing_skipped_or_substituted_work',
        'NativeReceiptTests.test_wrong_build_target_or_missing_build',
    },
    "test_sapling_recovery_mutations.py": {
        'SaplingMutationObservationTests.test_later_guard_requires_unaffected_controls', 'SaplingMutationObservationTests.test_coupled_ock_requires_all_authentication_failures',
        'SaplingMutationObservationTests.test_agreement_does_not_constrain_later_failures',
    },
    "test_sapling_recovery_source.py": {
        'SourceArchiveTests.test_source_archive_excludes_unrelated_and_binds_manifest', 'SourceArchiveTests.test_mismatched_runtime_refuses_without_archive',
        'SourceArchiveTests.test_external_symlinks_are_not_copied', 'SourceArchiveTests.test_reader_identity_needs_no_git_and_detects_changes',
        'SourceArchiveTests.test_locked_sdk_checksum_and_tar_paths',
    },
    "test_ironwood_recovery.py": {
        'RecoveryReferenceTests.test_chacha20_poly1305_rfc8439', 'RecoveryReferenceTests.test_model_recovery_and_memo', 'RecoveryReferenceTests.test_reordered_calls_rejected',
        'RecoveryReferenceTests.test_wrong_seed_derived_esk_rejected', 'RecoveryReferenceTests.test_wrong_commitment_rejected', 'RecoveryReferenceTests.test_wrong_ephemeral_key_rejected',
        'RecoveryReferenceTests.test_foreign_and_duplicate_jobs_rejected', 'RecoveryReferenceTests.test_absence_has_no_fabricated_job',
        'RecoveryReferenceTests.test_summary_disagreement_rejected', 'RecoveryReferenceTests.test_ciphertext_authentication',
        'RecoveryReferenceTests.test_false_cannot_identify_the_first_action', 'RecoveryReferenceTests.test_script_prefix_requires_bound_recovery',
    },
    "test_ironwood_recovery_gate.py": {
        'IronwoodGateTests.test_poisons_preserve_job_and_have_exact_inventory', 'IronwoodGateTests.test_late_checks_keep_earlier_calls_unchanged',
        'IronwoodGateTests.test_copied_trace_and_output_keep_the_corrected_index',
        'IronwoodGateTests.test_failure_boundaries', 'IronwoodGateTests.test_final_candidate_publication', 'IronwoodGateTests.test_old_rcm_request',
    },
    "test_sapling_balance.py": {
        'SaplingBalanceReference.test_native_fixture_openings', 'SaplingBalanceReference.test_residual_signs_and_occurrences', 'SaplingBalanceReference.test_domains_and_no_wrap',
        'SaplingBalanceReference.test_cofactor_full_group_and_subgroup', 'SaplingBalanceReference.test_same_count_evidence_substitutions',
        'SaplingBalanceReference.test_model_finite_association_not_universal_injectivity',
    },
    "script_sigops_legacy_evidence.py": {
        'LegacyEvidence.test_unchanged', 'LegacyEvidence.test_receipt_mutations', 'LegacyEvidence.test_native_no_work', 'LegacyEvidence.test_mutant_no_work',
        'LegacyEvidence.test_decoder_no_work', 'LegacyEvidence.test_build_no_work', 'LegacyEvidence.test_driver_swaps', 'LegacyEvidence.test_decoder_target',
        'LegacyEvidence.test_build_targets', 'LegacyEvidence.test_input_binding', 'LegacyEvidence.test_launch_contract', 'LegacyEvidence.test_launch_inventory',
        'LegacyEvidence.test_build_output_binding', 'LegacyEvidence.test_sdk_configuration',
    },
    "script_sigops_route_controls.py": {
        'SavedRoute.test_unchanged_execution', 'SavedRoute.test_missing_native_requests', 'SavedRoute.test_missing_parent_exchanges',
        'SavedRoute.test_job_and_receipt_accounting', 'SavedRoute.test_failed_positive_script', 'SavedRoute.test_foreign_execute_context',
        'SavedRoute.test_unrelated_snapshot_field', 'SavedRoute.test_route_case_inventory', 'SavedRoute.test_probe_interval_and_finalize',
        'SavedRoute.test_session_termination_and_order', 'SavedRoute.test_probe_disposition', 'SavedRoute.test_failed_successor_script',
    },
    "test_script_vm_reference.py": {
        'ScriptVMReference.test_inventory', 'ScriptVMReference.test_fixed_source_witnesses', 'ScriptVMReference.test_hand_derived_traces', 'ScriptVMReference.test_index_arity_precedes_width',
    },
    "test_script_vm_capsule.py": {
        'CapsuleControls.test_export_unpack_and_reconsume_without_original', 'CapsuleControls.test_detached_positive_and_identity',
        'CapsuleControls.test_same_count_case_substitution_rejected', 'CapsuleControls.test_same_count_family_substitution_rejected',
        'CapsuleControls.test_missing_and_substituted_contents_rejected', 'CapsuleControls.test_resealed_positive_association_rejected',
        'CapsuleControls.test_original_path_never_falls_back', 'CapsuleControls.test_omitted_source_inventory_rejected',
        'CapsuleControls.test_changed_binary_and_contract_pair_rejected', 'CapsuleControls.test_unsafe_archive_members_rejected',
    },
    "test_script_sigops_reference.py": {
        'ScriptSigopsReference.test_literal_source_witnesses', 'ScriptSigopsReference.test_inventory_and_zero_execution_rejected',
        'ScriptSigopsReference.test_evidence_omissions', 'ScriptSigopsReference.test_faults_against_unchanged_oracle',
        'ScriptSigopsReference.test_weakened_predicate_and_coupled_execution', 'ScriptSigopsReference.test_required_qualification_inventory',
    },
    "shielded_history_reference.py": {
        'FiniteHistory.test_base_activation_and_repeated_roots', 'FiniteHistory.test_exact_events_spans_multiplicity_and_namespaces',
        'FiniteHistory.test_duplicate_rejection_and_continuation', 'FiniteHistory.test_owning_parent_anchor_and_prior_roots',
        'FiniteHistory.test_exact_map_and_sequence_distinguish_substitutions',
        'FiniteHistory.test_activation_preserves_previous_pool_history_and_occurrence_identity',
        'FiniteHistory.test_inactive_and_full_history_replay',
    },
    "shielded_history_evidence.py": {
        'EvidenceControls.test_complete_pages_source_and_generation', 'EvidenceControls.test_equal_count_stream_must_keep_order_and_occurrence',
        'EvidenceControls.test_continuation_requires_exact_retry_and_successor_generations',
        'EvidenceControls.test_exact_dormant_observation', 'EvidenceControls.test_snapshot_and_coordinates_reject_coercion',
        'EvidenceControls.test_refusal_freshness_uses_owning_wire_nullifiers',
    },
    "note_tree_trace_regressions.py": {
        'NoteTreeTraceRegressions.test_retained_successes_and_parent_refusal', 'NoteTreeTraceRegressions.test_four_original_poisons',
        'NoteTreeTraceRegressions.test_same_count_foreign_observation_with_corrected_context', 'NoteTreeTraceRegressions.test_nested_schema_and_serialized_types',
        'NoteTreeTraceRegressions.test_native_lean_checks_causality_not_only_expected_result', 'NoteTreeTraceRegressions.test_native_lean_early_and_hashed_refusals',
        'NoteTreeTraceRegressions.test_hash_refusal_requires_actual_parent_root_disagreement',
        'NoteTreeTraceRegressions.test_real_wire_restart_and_exceptional_zero',
    },
    "orchard_action_context.py": {
        'ContextControls.test_context_controls_change_the_named_ordered_fields',
        'ContextControls.test_context_manifest_cannot_relabel_a_different_block',
    },
    "orchard_action_omission_rehearsal_controls.py": {
        'OmissionRehearsalControls.test_fast_harness_reducer_flow_passes',
        'OmissionRehearsalControls.test_real_data_rehearsal_derives_all_expectations',
    },
    "orchard_action_omission.py": {
        'OrchardActionOmissionTests.test_matrix_validation_requires_proof_binding_positive_and_final_multi_action',
        'OrchardActionOmissionTests.test_same_count_semantic_controls_and_weak_checker_detector',
        'OrchardActionOmissionTests.test_real_mutant_provenance_patch_reconstruction_and_cleanup',
        'OrchardActionOmissionTests.test_rejects_consumed_copy_drift_unrelated_lock_drift_and_missing_patch',
        'OrchardActionOmissionTests.test_failure_safe_capture_retains_incomplete_streams',
        'OrchardActionOmissionTests.test_post_cleanup_replay_manifest_accounting_and_mixed_sibling',
    },
    "orchard_action_prepared.py": {
        'PreparedCaptureTests.test_public_capture_survives_private_fixture_cleanup',
        'PreparedCaptureTests.test_later_failure_retains_the_closed_public_capture',
        'PreparedCaptureTests.test_missing_truncated_changed_and_summary_only_streams_are_refused',
        'PreparedCaptureTests.test_different_session_cannot_replace_the_original',
        'PreparedCaptureTests.test_same_count_resealed_foreign_exchange_is_refused',
        'PreparedCaptureTests.test_omission_misattribution_is_refused_without_native_executions',
        'PreparedCaptureTests.test_omission_inventory_rejects_duplicates_and_missing_ids',
    },
    "orchard_action_relation.py": {
        'ReplayControls.test_exact_echo_not_just_output_or_count', 'ReplayControls.test_null_is_not_a_missing_result_or_identity',
        'ReplayControls.test_total_primitive_canonical_field_result', 'ReplayControls.test_traces_distinguish_case_domain_and_bit_order',
    },
    "history_reference_controls.py": {
        'HistoryReferenceControls.test_published_zip221_singleton', 'HistoryReferenceControls.test_all_versions_through_64_leaves',
        'HistoryReferenceControls.test_omissions_and_epoch_domain', 'HistoryReferenceControls.test_compact_boundaries_and_work',
        'HistoryReferenceControls.test_original_counts_and_post_block_roots', 'HistoryReferenceControls.test_ordered_metadata_uses_endpoints_not_extrema',
        'HistoryReferenceControls.test_v1_v2_original_bundles',
    },
    "history_stage_runtime_controls.py": {
        'HistoricalStageControls.test_exact_old_and_new_epoch_trace', 'HistoricalStageControls.test_rejects_omitted_round_and_stale_job',
        'HistoricalStageControls.test_rejects_same_width_lies_and_foreign_epoch', 'HistoricalStageControls.test_rejects_different_raw_capture_or_executable',
    },
    "historical_history_evidence_controls.py": {
        'StageEvidenceControls.test_finalize_omission_and_substitution', 'StageEvidenceControls.test_same_total_rounds_wrong_branch_or_preimage',
        'StageEvidenceControls.test_stale_identity_and_exact_echo_wrong_digest', 'StageEvidenceControls.test_pool_result_bound_to_genuine_job_and_retained_old_history',
        'SemanticInventoryControls.test_missing_v1_v3_or_same_format_reset', 'SemanticInventoryControls.test_structural_substitutions_keep_same_cardinality',
        'StageEvidenceControls.test_native_backend_identity_must_close',
    },
    "history_review_evidence_controls.py": {
        'TimestampObservationControls.test_full_scope_healthy_and_minimum_timestamp_positives', 'TimestampObservationControls.test_poison_inventory',
        'TimestampObservationControls.test_review_reproduction_truncated_payload', 'CaseInventoryControls.test_exact_inventory_handles_unrelated_diagnostics',
        'CaseInventoryControls.test_every_individual_omission_and_substitution', 'CaseInventoryControls.test_whole_family_cannot_disappear_or_be_replaced_by_markers',
        'CaseInventoryControls.test_different_echo_and_same_error_is_not_the_named_case', 'CaseInventoryControls.test_duplicate_keys_and_numeric_coercions_are_not_evidence',
    },
    "catalog_requirements.py": {
        'CatalogRequirements.test_backlog_cannot_precede_a_prerequisite',
        'CatalogRequirements.test_primitive_job_cannot_disappear_from_its_routes',
        'CatalogRequirements.test_reviewed_zip221_locator_cannot_revert', 'CatalogRequirements.test_future_zip_dispositions_do_not_imply_deployment',
    },
    "catalog_views.py": {'CatalogViews.test_semantics_view_does_not_infer_full_header_or_native_completeness'},
    "source_package_regressions.py": {
        'SourcePackageRegressions.test_empty_export_publishes_only_the_verified_tree',
        'ZipSourcePackageRegressions.test_zip_source_deterministic_staging_and_failed_publish',
        'ZipSourcePackageRegressions.test_zip_source_boundary_defects', 'ZipSourcePackageRegressions.test_zip_source_metadata_and_same_count_dangling_override',
    },
    "cross_pool_accounting_evidence.py": {
        'CrossPoolAccountingEvidenceControls.test_source_inventory_is_complete_and_separating',
        'CrossPoolAccountingEvidenceControls.test_source_consumer_rejects_omission_and_same_count_substitution',
        'CrossPoolAccountingEvidenceControls.test_projection_inventory_keeps_pool_association_and_gross_flows',
        'CrossPoolAccountingEvidenceControls.test_mutation_inventory_covers_each_separating_arithmetic_role',
        'ArithmeticMutationClassifier.test_mutation_refuses_incomplete_or_substituted_inventory',
        'ArithmeticMutationClassifier.test_mutation_refuses_wrong_schema_types_and_duplicate_keys',
        'ArithmeticMutationClassifier.test_mutation_refuses_reject_all_unrelated_change_and_wrong_stage',
        'ArithmeticMutationClassifier.test_mutation_separates_execution_failure_and_blocked_run',
        'ArithmeticMutationClassifier.test_mutation_requires_precise_impact_and_unchanged_positive',
        'CrossPoolAccountingEvidenceControls.test_source_witnesses_reject_wrong_sign_schedule_and_fee_stage',
    },
    "cross_pool_mixed_evidence.py": {
        'CrossPoolMixedEvidenceControls.test_ordered_flow_keeps_gross_pool_contributions_and_fee',
        'CrossPoolMixedEvidenceControls.test_inventory_and_same_count_occurrence_substitution_are_rejected',
        'CrossPoolMixedEvidenceControls.test_synthetic_equal_bytes_keep_disabled_zero_balance_namespaces_separate',
        'CrossPoolMixedEvidenceControls.test_supplied_total_witness_requires_late_amount_branch_and_healthy_retry',
        'CrossPoolMixedEvidenceControls.test_exact_sprout_mapping_rejects_same_key_payload_and_silent_extra',
        'CrossPoolMixedEvidenceControls.test_snapshot_schema_and_trace_reference_refuse_malformed_state',
        'CrossPoolMixedEvidenceControls.test_sprout_append_requires_associated_parent_and_installed_tree',
    },
    "v6_original_reference_controls.py": {
        'V6SyntheticReferenceControls.test_frozen_ids_families_and_strict_requests',
        'V6SyntheticReferenceControls.test_every_frozen_expectation_is_rederived_from_its_original_request',
        'V6SyntheticReferenceControls.test_successes_bind_complete_physical_views_and_opaque_reconstruction',
        'V6SyntheticReferenceControls.test_mandatory_zero_ironwood_count_and_present_zero_tail_remain_distinct',
        'V6SyntheticReferenceControls.test_pool_and_occurrence_swaps_are_detected_by_frozen_source_records',
        'V6SyntheticReferenceControls.test_all_format_and_late_v6_blocks_bind_every_occurrence',
        'V6SyntheticReferenceControls.test_deliberate_envelope_compactsize_and_truncation_controls_have_individual_codes',
        'V6SyntheticReferenceControls.test_budget_dimensions_are_independent',
        'V6SyntheticReferenceControls.test_same_shape_pools_retain_distinct_rich_signed_payloads',
        'V6SyntheticReferenceControls.test_r3_refusal_precedence_matrix_is_physically_first',
        'V6SyntheticReferenceControls.test_r5_boundary_and_compactsize_witnesses_are_content_distinct',
        'V6OriginalReferenceControls.test_retained_originals_have_frozen_manifest_index_block_and_slice_bindings',
        'V6OriginalReferenceControls.test_native_cases_remain_original_or_single_explicit_original_byte_edits',
    },
    "v6_original_runner_controls.py": {
        'V6OriginalRunnerControls.test_case_inventory_rejects_all_omitted_pool_and_multiple_v6_substitutions',
        'V6OriginalRunnerControls.test_native_inventory_rejects_omitted_or_duplicate_originals',
        'V6OriginalRunnerControls.test_genuine_multiple_v6_positive_precedes_all_poison_controls',
        'V6OriginalRunnerControls.test_poison_consumer_rejects_missing_duplicate_or_wrong_target',
        'V6OriginalRunnerControls.test_reconcile_rejects_duplicate_ids_types_and_unexpected_records',
        'V6OriginalRunnerControls.test_invoke_rejects_unbound_or_duplicate_json_process_evidence',
        'V6OriginalRunnerControls.test_binding_consumer_rejects_stale_source_dependency_and_executable',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_missing_or_fabricated_work',
        'V6OriginalRunnerControls.test_mutation_consumer_accepts_complete_hash_bound_evidence',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_empty_hash_bound_witness',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_unrelated_hash_bound_witness_error',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_malformed_hash_bound_witness_json',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_truncated_hash_bound_witness_json',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_extra_hash_bound_witness_error',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_contradictory_claimed_witness_summary',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_substituted_build_step',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_reordered_build_steps',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_duplicate_build_step',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_inconsistent_module_inventory',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_compiler_outside_selected_context',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_nonempty_irrelevant_patch',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_proof_build_omission',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_contradictory_witness_stderr',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_producer_plan_omitting_an_intermediate_proof',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_error_in_successful_build_log',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_fatal_build_stderr',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_failed_baseline_build_log',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_empty_compiled_proof_root',
        'V6OriginalRunnerControls.test_mutation_consumer_rejects_unloadable_compiled_proof_root',
        'V6OriginalRunnerControls.test_checked_writer_inventory_rejects_missing_case_and_changed_expected_bytes',
    },
    "mixed_block_reference_controls.py": {
        'MixedBlockReferenceTests.test_static_identity_set_and_semantic_boundaries',
        'MixedBlockReferenceTests.test_frozen_whole_block_anchors_match_complete_observations',
        'MixedBlockReferenceTests.test_every_positive_has_exact_complete_occurrences_and_dto_fields',
        'MixedBlockReferenceTests.test_header_identity_and_raw_fingerprint_use_different_hex_conventions',
        'MixedBlockReferenceTests.test_effective_v2_raw_words_five_and_six_are_not_flagged_formats',
        'MixedBlockReferenceTests.test_positive_orchard_bundle_uses_the_admitted_flag_subset',
        'MixedBlockReferenceTests.test_authorization_tree_uses_ff_placeholders_leaf_padding_and_raw_child_order',
        'MixedBlockReferenceTests.test_tree_shapes_repetition_and_named_observations_are_distinct',
        'MixedBlockReferenceTests.test_non_tail_duplicate_is_not_the_historical_tail_mutation',
        'MixedBlockReferenceTests.test_auth_only_change_preserves_effect_root_but_changes_authorization_root',
        'MixedBlockReferenceTests.test_parent_context_and_zero_terminator_are_bound_to_the_combined_message',
        'MixedBlockReferenceTests.test_offset_exact_binds_original_spans',
        'MixedBlockReferenceTests.test_refusals_are_prehash_and_modelled_individually',
        'MixedBlockReferenceTests.test_negative_witnesses_bind_original_prefix_and_failure_sites',
        'MixedBlockReferenceTests.test_negative_witnesses_reject_rotated_early_failures',
        'MixedBlockReferenceTests.test_nested_noncanonical_compact_is_distinct_from_late_truncation',
        'MixedBlockReferenceTests.test_leading_zero_fingerprint_is_raw_and_distinct_from_header_identity',
        'MixedBlockReferenceTests.test_trace_is_grouped_raw_and_reuses_a_computed_observation',
        'MixedBlockReferenceTests.test_pinned_public_native_overlap_is_eligible_but_not_contextual_admission',
        'MixedBlockReferenceTests.test_complete_v6_dto_is_bound_to_independently_decoded_source_fields',
        'MixedBlockReferenceTests.test_v6_leaves_distinguish_real_authorization_odd_parity_and_repeated_ordinals',
        'MixedBlockReferenceTests.test_v6_auth_only_proof_change_preserves_effects_and_shifts_later_source_intervals',
        'MixedBlockReferenceTests.test_v6_blake_transport_version_is_explicit_while_v5_and_sha_stay_legacy',
    },
    "mixed_block_integrity.py": {
        'MixedBlockIntegrity.test_intact_observations_are_accepted',
        'MixedBlockIntegrity.test_missing_and_count_preserving_duplicate_cases_are_rejected',
        'MixedBlockIntegrity.test_missing_tree_and_combined_layers_are_rejected',
        'MixedBlockIntegrity.test_coordinate_corrected_donor_is_rejected',
        'MixedBlockIntegrity.test_foreign_header_and_suffix_are_rejected',
        'MixedBlockIntegrity.test_header_negatives_cannot_be_credited_before_combination',
        'MixedBlockIntegrity.test_native_record_comparison_is_complete',
        'MixedBlockIntegrity.test_stale_source_profile_contract_or_provider_is_rejected',
    },
    "mixed_block_runner_controls.py": {
        'MixedBlockRunnerControls.test_intact_ordinary_runner_credits_separate_control_executions',
        'MixedBlockRunnerControls.test_runner_rejects_missing_or_count_preserving_transport_launches',
        'MixedBlockRunnerControls.test_runner_rejects_a_summary_or_stale_transcript_in_place_of_launch',
        'MixedBlockRunnerControls.test_runner_rejects_missing_live_poisons_even_with_executed_unit_tests',
        'MixedBlockRunnerControls.test_direct_slot_evidence_cannot_cover_a_missing_prepared_family',
        'MixedBlockRunnerControls.test_runner_rejects_early_site_and_count_preserving_negative_substitutions',
        'MixedBlockRunnerControls.test_runner_rejects_the_right_refusal_at_the_wrong_occurrence',
        'MixedBlockRunnerControls.test_count_preserving_v5_only_inputs_cannot_replace_multi_v6',
        'MixedBlockRunnerControls.test_genuine_scope_requires_bound_completion_and_nu7',
        'MixedBlockRunnerControls.test_exact_sha256d_inventory_rejects_the_executed_single_sha_role',
        'MixedBlockRunnerControls.test_mixed_accounting_does_not_count_overlapping_families_or_unsent_results_as_commands',
    },
    "mixed_block_context_regressions.py": {
        'MixedBlockContextRegressions.test_retained_session_requires_poison_preservation_and_followup_consumption',
        'MixedBlockContextRegressions.test_activation_constructs_the_old_root_before_the_new_epoch_root',
        'MixedBlockContextRegressions.test_v6_pool_coverage_distinguishes_omitted_bundles_and_unflagged_aliases',
        'MixedBlockContextRegressions.test_foreign_history_echo_cannot_pass_truthful_trace',
        'MixedBlockContextRegressions.test_v5_compact_reader_rejects_noncanonical_wire',
    },
    "zip244_inventory_controls.py": {
        'Zip244InventoryControls.test_exact_independent_inventory_accepts_the_canonical_cases',
        'Zip244InventoryControls.test_omitted_frozen_slot_is_rejected',
        'Zip244InventoryControls.test_preserved_id_duplicate_literal_is_rejected',
        'Zip244InventoryControls.test_label_preserved_context_substitution_is_rejected',
        'Zip244InventoryControls.test_missing_shielded_context_subfamily_is_rejected',
        'Zip244InventoryControls.test_omitted_or_reversed_distinguishing_pair_is_rejected',
        'Zip244InventoryControls.test_generator_omission_fails_through_the_ordinary_gate_runner',
        'Zip244InventoryControls.test_comparator_omission_fails_through_the_ordinary_gate_runner',
        'Zip244InventoryControls.test_pinned_single_cannot_bless_an_earlier_lean_refusal',
        'Zip244InventoryControls.test_context_refusals_do_not_credit_other_boundaries',
        'Zip244InventoryControls.test_refusal_policy_bypass_fails_through_the_ordinary_gate_runner',
        'Zip244InventoryControls.test_native_comparator_omission_fails_through_the_ordinary_gate_runner',
        'Zip244InventoryControls.test_native_applicability_suppression_fails_through_the_ordinary_gate_runner',
        'Zip244InventoryControls.test_individual_native_applicability_cannot_be_suppressed',
        'Zip244InventoryControls.test_post_validation_cull_fails_before_subprocess_dispatch',
        'Zip244InventoryControls.test_generated_lane_lineage_binds_jobs_source_context_and_exclusions',
        'Zip244InventoryControls.test_launched_failure_retains_raw_output_without_association',
        'Zip244InventoryControls.test_native_response_omission_substitution_and_comparison_skip_are_distinct',
    },
    "zip244_semantic_obligations.py": {
        'Zip244SemanticObligations.test_exact_independent_semantic_obligations_accept',
        'Zip244SemanticObligations.test_259_row_reproduction_fails_at_semantic_inventory_boundary',
        'Zip244SemanticObligations.test_every_curated_cell_is_required_even_when_its_family_remains',
        'Zip244SemanticObligations.test_original_id_cannot_hide_a_duplicate_request',
        'Zip244SemanticObligations.test_tag_ciphertext_offset_and_decoded_width_must_match_the_cell',
        'Zip244SemanticObligations.test_label_preserved_empty_source_substitutions_are_rejected',
        'Zip244SemanticObligations.test_same_length_and_wrong_class_shielded_substitutions_are_rejected',
        'Zip244SemanticObligations.test_typed_native_declarations_are_independently_bound',
        'Zip244SemanticObligations.test_fresh_upstream_generator_preserves_independent_obligations',
        'Zip244SemanticObligations.test_upstream_spend_only_equals_empty_is_rejected_before_dispatch',
        'Zip244SemanticObligations.test_upstream_equalized_sapling_proof_order_is_rejected',
        'Zip244SemanticObligations.test_upstream_sapling_scalar_boundary_mutation_is_rejected',
        'Zip244SemanticObligations.test_upstream_bounded_surrounding_mutation_is_rejected',
        'Zip244SemanticObligations.test_typed_native_source_qualification_precedes_eligibility',
    },
    "zip244_prepared_controls.py": {
        'Zip244PreparedControls.test_exact_compiled_context_rows_are_accepted',
        'Zip244PreparedControls.test_missing_context_record_is_rejected',
        'Zip244PreparedControls.test_duplicate_context_record_is_rejected',
        'Zip244PreparedControls.test_substituted_context_record_is_rejected',
        'Zip244PreparedControls.test_false_context_record_is_rejected',
    },
    "zip244_transport_controls.py": {
        'TransportControls.test_complete_campaign_pairs_obligations_to_invocations',
        'TransportControls.test_gate_rejects_omitted_original_campaign_after_later_checks',
        'TransportControls.test_one_leaf_or_primitive_obligation_cannot_disappear',
        'TransportControls.test_duplicate_and_count_preserving_substitution_are_rejected',
        'TransportControls.test_id_does_not_cover_foreign_selector_outcome_or_command',
        'TransportControls.test_missing_command_is_not_completion',
        'TransportControls.test_job_trace_cannot_earn_other_same_code_credits',
        'TransportControls.test_earlier_sibling_cannot_mask_targeted_association',
        'TransportControls.test_exact_echo_must_isolate_one_false_digest',
    },
    "v5_zip244_reference.py": {
        'Zip244ReferenceTests.test_compact_size_reader_accepts_exact_width_boundaries',
        'Zip244ReferenceTests.test_zero_overlong_compact_reproductions_are_source_refusals',
        'Zip244ReferenceTests.test_truncated_extended_compact_prefix_is_a_source_refusal',
        'Zip244ReferenceTests.test_noncanonical_compact_cases_cover_all_v5_fields_and_live_operations',
        'Zip244ReferenceTests.test_orchard_proof_length_remains_an_opaque_raw_source_field',
        'Zip244ReferenceTests.test_signed_previous_outputs_cover_exact_i64_messages_and_native_domain',
        'Zip244ReferenceTests.test_signed_negative_fixture_rejects_reference_range_narrowing',
        'Zip244ReferenceTests.test_signed_malformed_json_translation_and_native_exclusion_are_input_derived',
        'Zip244ReferenceTests.test_signed_acp_unselected_values_are_equal_only_after_actual_comparison',
        'Zip244ReferenceTests.test_signed_obligation_registry_rejects_id_preserved_value_and_ordinal_substitutions',
        'Zip244ReferenceTests.test_signed_validator_accepts_r3_job_normalization_but_not_noninteger_jobs',
    },
    "utxo_provenance_controls.py": {
        'OriginalByteControls.test_six_disjoint_transaction_domains_and_exact_intervals',
        'OriginalByteControls.test_existing_mixed_bytes_preserve_repeated_occurrences_without_authorization_claim',
        'OriginalByteControls.test_genesis_empty_and_exact_original_identity',
        'OriginalByteControls.test_modern_vector_order_selection_shielded_and_anyonecanpay',
        'SourceComponentControls.test_script_boundary_skips_numbering_and_accounting',
        'SourceComponentControls.test_lifetime_reuse_and_parent_id_vacancy',
        'SourceComponentControls.test_input_cut_refusals_and_configured_maturity',
        'SourceComponentControls.test_permuted_inputs_are_not_inferred_from_net_inventory',
        'ObservationControls.test_exact_snapshot_and_native_scope',
        'ObservationControls.test_keyed_snapshot_requires_encoding_even_at_genesis',
        'ObservationControls.test_keyed_snapshot_distinguishes_relocations_and_swaps',
        'ObservationControls.test_correct_key_changed_or_missing_fields',
        'ObservationControls.test_same_length_and_tip_do_not_bind_alternate_parent',
        'ObservationControls.test_missing_and_duplicate_pages_on_a_real_second_boundary',
        'ObservationControls.test_header_window_is_bounded_but_original_prefix_is_complete',
        'ObservationControls.test_native_rejection_must_end_at_the_targeted_job',
        'ObservationControls.test_execution_report_rejects_omitted_and_substituted_evidence',
    },
    "utxo_provenance_inventory_controls.py": {
        'ConsumerInventoryControls.test_exact_reviewed_consumer_ids_and_coordinates',
        'ConsumerInventoryControls.test_plan_rejects_all_v6_consumers_omitted',
        'ConsumerInventoryControls.test_plan_rejects_only_shielded_consumer_omitted',
        'ConsumerInventoryControls.test_plan_rejects_same_count_duplicate_transparent',
        'ConsumerInventoryControls.test_plan_rejects_wrong_original_occurrence',
        'ConsumerInventoryControls.test_collection_rejects_missing_actual_observation',
        'ConsumerInventoryControls.test_plan_rejects_missing_snapshot_or_competing_candidate',
        'ConsumerInventoryControls.test_representation_domains_reject_omission_and_substitution',
    },
    "adversarial_controls.py": {
        'AdversarialControls.test_edit_cannot_escape_into_an_attributed_or_meta_declaration',
        'AdversarialControls.test_same_verdict_does_not_hide_changed_decoded_input',
        'AdversarialControls.test_changed_operator_commitment_refuses_to_run',
        'AdversarialControls.test_omitted_required_positive_blocks_fast_command_before_build',
        'AdversarialControls.test_same_count_substitution_and_generated_shortfall_fail',
        'AdversarialControls.test_unreviewed_fast_operator_removal_cannot_redefine_the_gate',
        'AdversarialControls.test_parallel_mutations_preserve_receipt_order_and_resource_scope',
        'AdversarialControls.test_monitor_refusal_survives_serial_and_spawned_workers',
    },
    "review_capsule_controls.py": {
        'ReviewCapsuleControls.test_known_consistent_nu63_activation_predecessor_passes',
        'ReviewCapsuleControls.test_nu7_shape_passes_with_full_retained_header_context',
        'ReviewCapsuleControls.test_peer_component_digest_disagreement_fails',
        'ReviewCapsuleControls.test_duplicate_component_cannot_hide_missing_ironwood_nullifiers',
        'ReviewCapsuleControls.test_reserve_scalar_must_match_both_identities',
        'ReviewCapsuleControls.test_missing_logical_reserve_fails',
        'ReviewCapsuleControls.test_legacy_28_header_cache_fails',
        'ReviewCapsuleControls.test_multiplicity_count_and_whole_digest_controls_fail',
        'ReviewCapsuleControls.test_original_selected_manifest_digest_rejects_byte_tampering',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_reselected_peer_component_digest',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_reselected_duplicate_namespace',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_reselected_contradictory_scalar',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_reselected_duplicate_source',
        'ReviewCapsuleControls.test_selected_nu7_manifest_digest_rejects_byte_tampering',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_reselected_native_mutation_raw',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_missing_primary_positive_fee_repair',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_primary_repair_substituted_by_fee_negative',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_primary_repair_from_unrelated_parent',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_contradictory_primary_fee_accounting',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_primary_ledger_observation_substitution',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_fee_parent_snapshot_substitution',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_fee_overclaim_substitution',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_reselected_activation_seed_parent',
        'ReviewCapsuleControls.test_selected_nu7_capsule_rejects_reselected_reissuance_parent_accounting',
    },
    "offline_config_regressions.py": {
        'OfflineConfigurationRegressions.test_detects_authoring_drift_and_every_edited_output',
        'OfflineConfigurationRegressions.test_invalid_authored_fields_do_not_regenerate_outputs',
        'OfflineConfigurationRegressions.test_exchange_never_coerces_omits_or_accepts_duplicate_fields',
        'OfflineConfigurationRegressions.test_generation_is_path_independent_without_native_or_lean_tools',
        'OfflineConfigurationRegressions.test_matching_generated_profile_cannot_hide_a_stale_toolchain',
    },
    "measure_mainnet_stage_regressions.py": {
        'ChildrenCapabilityRegressions.test_missing_and_denied_children_interface_never_spawn',
        'ChildrenCapabilityRegressions.test_readable_empty_children_interface_allows_runner',
        'ChildrenCapabilityRegressions.test_children_enumeration_lost_during_stop_is_not_reaping',
        'MeasureMainnetStageRegressions.test_orphaned_separate_session_ignoring_term_is_reaped',
        'MeasureMainnetStageRegressions.test_stage_deadline_cleans_term_ignoring_runner',
        'MeasureMainnetStageRegressions.test_disk_budget_crossing_is_live_and_persisted',
        'MeasureMainnetStageRegressions.test_filesystem_reserve_stops_before_spawn',
        'MeasureMainnetStageRegressions.test_external_sigterm_persists_cancellation',
        'MeasureMainnetStageRegressions.test_completed_runner_error_is_not_reclassified',
        'MeasureMainnetStageRegressions.test_memory_guard_and_canopy_supervisor_receipt',
    },
    "mainnet_canopy_preflight_regressions.py": {
        'CanopyPreflightClose.test_ack_then_eof_allows_clean_database_exit',
        'CanopyPreflightClose.test_ack_is_not_success_when_exit_exceeds_the_bound',
        'CanopyPreflightClose.test_ack_is_not_success_after_unsolicited_output_or_nonzero_exit',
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


def unittest_identities(transcript: str, label: str, total: int, module: str = "__main__") -> list[str]:
    """Record each successful test by selected module, class and method."""
    rows = re.findall(r"^(test_[a-zA-Z0-9_]+) \(([^()\n]+)\)(?:\n[^\n]+)? \.\.\. "
                      r"(?:ok|[^\n]*\n(?:(?!test_[a-zA-Z0-9_]+ \().*\n)*?ok)$",
                      transcript, re.MULTILINE)
    identities = [owner if owner.endswith("." + method) else f"{owner}.{method}"
                  for method, owner in rows]
    identities = [module + name[len("__main__"):] if name.startswith("__main__.") else name
                  for name in identities]
    require(len(identities) == total and len(set(identities)) == total,
            f"{label}: successful unittest identity inventory is incomplete or duplicated")
    return sorted(identities)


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


# Discover in a separate interpreter, using the same unittest loader as the
# script. Never run the script's __main__ or treat its output as a test pass.
_DISCOVER_UNITTEST = """
import json, runpy, sys, types, unittest
path = sys.argv[1]
sys.path.insert(0, str(__import__('pathlib').Path(path).parent))
namespace = runpy.run_path(path, run_name='__qualification_discovery__')
module = types.SimpleNamespace(**namespace)
suite = unittest.defaultTestLoader.loadTestsFromModule(module)
def walk(item):
    if isinstance(item, unittest.TestSuite):
        for child in item:
            yield from walk(child)
    else:
        yield item.id()
print('ZPOON_UNITTEST_INVENTORY=' + json.dumps(list(walk(suite))))
"""


def discover_unittest(root: Path, output: Path, script: Path, args: tuple[str, ...]) -> tuple[list[str], dict[str, Any]]:
    discovery: list[dict[str, Any]] = []
    transcript, _, _ = run_process(root, output, script.stem + ".discovery",
                                    discovery_command(sys.executable, script, args), discovery)
    return discovery_identities(script, transcript), discovery[0]


def discovery_command(python: str, script: Path, args: tuple[str, ...]) -> list[str]:
    return [python, "-B", "-c", _DISCOVER_UNITTEST, str(script), *args]


def discovery_identities(script: Path, transcript: str) -> list[str]:
    rows = re.findall(r"^ZPOON_UNITTEST_INVENTORY=(.+)$", transcript, re.MULTILINE)
    require(len(rows) == 1, f"{script.stem}: unittest discovery did not report one inventory")
    found = json.loads(rows[0])
    require(isinstance(found, list) and all(isinstance(item, str) for item in found),
            f"{script.stem}: invalid unittest discovery inventory")
    prefix = "__qualification_discovery__."
    found = [script.stem + "." + item[len(prefix):] if item.startswith(prefix) else item for item in found]
    require(found and len(found) == len(set(found)), f"{script.stem}: empty or duplicate unittest discovery")
    return sorted(found)


def unittest_assessment(script: Path, family: str) -> dict[str, str]:
    return dict(role="harness/evidence reliability (execution accounting; test semantics vary)",
                prerequisite="selected Python interpreter and required test inputs",
                target=str(script), domain=family,
                observation="successful unittest identities; mandatory registered cases present")


def run_unittest_controls(root: Path, output: Path, *, gate: str, tests: tuple[str, ...], family: str,
                          script_args: dict[str, tuple[str, ...]] | None = None
                          ) -> tuple[dict[str, int], list[dict[str, Any]], list[dict[str, Any]]]:
    cases: list[dict[str, Any]] = []
    artifacts: list[dict[str, Any]] = []
    executed = 0
    for filename in tests:
        script = root / "tests" / filename
        require(script.is_file(), f"{gate}: required control script is missing: {script}")
        script_id = identity(script)
        args = (script_args or {}).get(filename, ())
        # Time the control, including discovery, outside the versioned native launch schema.
        started = time.monotonic()
        discovered, discovery = discover_unittest(root, output, script, args)
        required = {script.stem + "." + case for case in MANDATORY_CASES.get(filename, set())}
        missing = required - set(discovered)
        require(not missing, f"{script.stem}: required unittest identities absent from discovery: {sorted(missing)}")
        argv = [sys.executable, "-B", str(script), *args, "-v"]
        transcript, _, _ = run_process(root, output, script.stem, argv, cases)
        total, skipped = parse_unittest_count(transcript, script.stem)
        require(skipped == 0, f"{script.stem}: mandatory unittest controls were skipped")
        passed_ids = unittest_identities(transcript, script.stem, total, script.stem)
        require(passed_ids == discovered, f"{script.stem}: executed unittest identities differ from discovery")
        require(identity(script) == script_id, f"{script.stem}: control script changed during execution")
        passed = {name.rsplit(".", 1)[-1] for name in passed_ids}
        cases[-1].update(script=script_id, testsRun=total, skipped=skipped, executions=total,
                         wallSeconds=time.monotonic() - started,
                         passedCases=sorted(passed), passedTestIds=passed_ids, discovery=discovery,
                         **unittest_assessment(script, family))
        executed += total - skipped
    require(executed > 0, f"{gate}: no control test executed")
    return {family: executed}, cases, artifacts


def run_lean_integrity(root: Path, output: Path) -> tuple[dict[str, int], list[dict[str, Any]], list[dict[str, Any]]]:
    cases: list[dict[str, Any]] = []
    observed = set()
    for filename in ("lean_integrity_mutations.py", "offline_policy_drift.py", "upgrade_identity_lean_controls.py"):
        script = root / "tests" / filename
        require(script.is_file(), f"lean-integrity: required control script is missing: {script}")
        script_id = identity(script)
        discovery = None
        discovered = []
        argv = [sys.executable, "-B", str(script)]
        started = time.monotonic()
        if filename == "upgrade_identity_lean_controls.py":
            discovered, discovery = discover_unittest(root, output, script, ())
            required = {script.stem + "." + case for case in MANDATORY_CASES[filename]}
            require(required <= set(discovered), f"{script.stem}: required identity control absent from discovery")
            argv.append("-v")
        transcript, _, _ = run_process(root, output, script.stem, argv, cases)
        require(identity(script) == script_id, f"{script.stem}: control script changed during execution")
        if discovery is not None:
            total, skipped = parse_unittest_count(transcript, script.stem)
            require(skipped == 0, f"{script.stem}: mandatory unittest controls were skipped")
            passed_ids = unittest_identities(transcript, script.stem, total, script.stem)
            require(passed_ids == discovered, f"{script.stem}: executed identities differ from discovery")
            cases[-1].update(discovery=discovery, passedTestIds=passed_ids, testsRun=total, skipped=skipped)
        cases_seen = re.findall(r"^rejected: (.+?) \(", transcript, re.MULTILINE)
        if filename == "upgrade_identity_lean_controls.py":
            cases_seen.append("modeled upgrade missing from projection")
        if filename == "lean_integrity_mutations.py":
            require("passed: alternate private proof (unchanged logical contract)" in transcript,
                    "lean-integrity: alternate private proof did not pass")
        require(len(cases_seen) == len(set(cases_seen)) and not observed.intersection(cases_seen),
                f"lean-integrity: duplicate mutation receipt in {filename}")
        cases[-1].update(script=script_id, mutations=sorted(cases_seen), executions=len(cases_seen),
                         wallSeconds=time.monotonic() - started,
                         role="formal contract/integrity", prerequisite="working Lean toolchain and pristine build",
                         target=str(script), domain="registered elaborated mutation controls",
                         observation="named intended mutation rejections and required unchanged proof")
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
    import concrete_sha_qualification as concrete_sha
    concrete_sha.arguments(subcommands)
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
    import nu8_protocol_sinsemilla_gate as protocol
    local_tree = subcommands.add_parser(protocol.GATE)
    local_tree.set_defaults(run_component=protocol.run)
    protocol.arguments(local_tree)
    import nu8_redjubjub_challenge as redjubjub
    redjubjub.component_arguments(subcommands.add_parser(redjubjub.GATE))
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


def gate_assessment(gate: str) -> dict[str, Any]:
    """Use the existing gate/source registration, not a second gate inventory."""
    from execution import CONTROL_GATES, CONTROL_SCRIPTS, INVESTIGATIVE_GATES
    registered = CONTROL_GATES.get(gate) or INVESTIGATIVE_GATES.get(gate, {})
    # Component gates carry their exact observed families and caller on the
    # receipt. Only the common obligations are shared across domains here.
    if gate == "linux-supervisor":
        assessment = dict(roles=["harness/evidence reliability"], prerequisites="Linux process groups and child supervision",
                          domain="complete job tree", observation="termination, resource and reaping outcomes")
    elif gate == "historical-retention":
        assessment = dict(roles=["harness/evidence reliability", "native boundary/conformance"],
                          prerequisites="retained historical run and matching provider identities",
                          domain="retained profile handoff", observation="parity and mismatched handoff rejection")
    else:
        assessment = dict(registered.get("assessment", {
            "roles": ["feature behavior", "native boundary/conformance", "harness/evidence reliability"],
            "prerequisites": "selected source, probe and gate-specific inputs listed in the execution command",
            "domain": gate,
            "observation": "per-case probe or reference outcomes and associated receipts, grouped by family",
        }))
    assessment["target"] = gate
    assessment["registeredFamilies"] = sorted(registered.get("families", ()))
    assessment["registeredSources"] = list(CONTROL_SCRIPTS.get(gate, registered.get("sources", ())))
    return assessment


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    command_arguments(parser)
    arguments = parser.parse_args()
    started = time.monotonic()
    cpu_started = time.process_time()
    children_started = resource.getrusage(resource.RUSAGE_CHILDREN)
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
    if failure is None and (not families or any(type(value) is not int or value <= 0 for value in families.values())):
        failure = "qualification reported no work for a required family"
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    assessment = gate_assessment(arguments.gate)
    assessment.update(command=sys.argv, observedFamilies=sorted(families),
                      wallSeconds=time.monotonic() - started, selfCpuSeconds=time.process_time() - cpu_started,
                      reapedChildCpuSeconds=(children.ru_utime + children.ru_stime -
                                             children_started.ru_utime - children_started.ru_stime))
    receipt = {"schemaVersion": 1, "gate": arguments.gate, "status": "passed" if failure is None else "failed",
               "families": families, "executions": sum(families.values()), "cases": cases, "artifacts": artifacts,
               "failure": failure}
    # Component readers reconstruct their exact versioned receipts, including
    # the complete artifact list. Keep non-deterministic costs in the run log.
    if hasattr(arguments, "run_component"):
        print(json.dumps({"execution": assessment}, sort_keys=True), flush=True)
    else:
        receipt["execution"] = assessment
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
