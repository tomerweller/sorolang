# Compatibility

Soro is experimental. Backward compatibility is not a priority. Prefer a
smaller, clearer design over compatibility aliases or shims. When changing
an API or syntax, update affected libraries, examples, tests and documentation.

Use the [change-specific checks](tests/README.md#choose-local-checks) before
pushing. Put example tests in adjacent `.test.soro` files so CI discovers them.

# Merging changes

Agents may merge their completed changes automatically, including into `main`,
without waiting for operator approval. Respect required checks and branch protections.

# Writing for readers

Write documentation, READMEs, release notes, and other written materials for
readers who haven't seen the project plan. Describe the feature, its status,
or its limitations directly. Avoid internal milestone names, phase numbers,
and tracking labels unless they matter to the reader. If they do, explain
what they mean on first use.

For example, write “Soro is experimental and targets Soroban protocol 30 by
default” rather than referring to the “M8 prototype.”
