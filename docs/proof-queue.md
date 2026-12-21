# Proof queue audit boundary

The active proof queue is a local coordination artifact. It may contain temporary
claims, handoffs, and agent-specific notes that are not ready for publication.
Keep that file at `docs/proof-queue.local.md`. It is ignored by Git intentionally.

Only durable audit facts belong in versioned files:

- catalogue status and provenance belong in `catalog/`;
- completed verification belongs in the relevant catalogue entry and its review
  record;
- a public queue snapshot must be copied to a separately reviewed file, with a
  date and the source revision recorded.

## Local queue row schema

When the local queue uses a Markdown table, each live row must have these columns:

`ID`, `Draft module`, `Owner`, `Status`, `Last checked`, and `Scope`

`Status` is one of `claimed`, `handoff`, `pending-verification`, `on-hold`, or
`done`. `Owner` is an explicit human or agent label. A row without an owner or
last-check date is not an auditable claim. Historical notes may remain below the
live table, but must be labelled historical and are not interpreted as current
status.

Run `python3 scripts/check_proof_queue.py` to validate the local file when it is
present. The checker succeeds when no local queue exists, which keeps clean
checkouts and public releases reproducible.
