"""Compare source-derived native JSON, including integer vs Boolean and exact field sets."""


def exact(actual, expected, label):
    if type(actual) is not type(expected):
        raise ValueError(label)
    if isinstance(expected, dict):
        if actual.keys() != expected.keys():
            raise ValueError(label)
        for key, value in expected.items():
            exact(actual[key], value, label)
    elif isinstance(expected, list):
        if len(actual) != len(expected):
            raise ValueError(label)
        for actual_item, expected_item in zip(actual, expected):
            exact(actual_item, expected_item, label)
    elif actual != expected:
        raise ValueError(label)
