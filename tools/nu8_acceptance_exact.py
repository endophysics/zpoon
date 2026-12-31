"""Compare source-derived native JSON, including integer vs Boolean and exact field sets."""

from nu8_reports import identical


def exact(actual, expected, label):
    if not identical(actual, expected):
        raise ValueError(label)
