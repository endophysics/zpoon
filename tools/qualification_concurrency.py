"""Bounded parallelism for jobs with private build and evidence directories."""
from __future__ import annotations

from collections.abc import Callable, Iterable, Sized
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
import os
from typing import TypeVar

_T = TypeVar("_T")


def mutation_jobs() -> int:
    value = os.environ.get("ZPOON_QUALIFICATION_JOBS", "1")
    if value not in ("1", "2"):
        raise ValueError("ZPOON_QUALIFICATION_JOBS must be 1 or 2")
    return int(value)


def ordered_mutation_map(function: Callable[..., _T], *inputs: Iterable[object], jobs: int) -> list[_T]:
    """Return results in selection order, joining workers even on failure.

    Linux resource sampling is scoped to the supervisor process's descendants.
    Give each job its own supervisor rather than sharing one across threads.
    """
    if jobs == 1 or any(isinstance(values, Sized) and len(values) < 2 for values in inputs):
        return list(map(function, *inputs))
    with ProcessPoolExecutor(max_workers=jobs, mp_context=get_context("spawn")) as executor:
        return list(executor.map(function, *inputs))
