"""Roles belong to the link between a theory and a work, never to the work alone."""

ROLES = {"original", "proof", "model", "derivation", "conjecture", "background", "formalization"}


def check_references(theory, bib, where):
    keys = theory.get("ref", [])
    if not isinstance(keys, list) or not all(isinstance(k, str) for k in keys):
        return [f"{where}: ref must be a list of bibliography keys"]
    errors = [f"{where}: unknown bibliography key {k!r}" for k in keys if k not in bib]
    if len(set(keys)) != len(keys):
        errors.append(f"{where}: duplicate ref key")
    links = theory.get("ref_roles", [])
    if not isinstance(links, list):
        return errors + [f"{where}: ref_roles must be a list"]
    props, crosslist = theory.get("propositions"), theory.get("crosslist")
    valid = {p["id"] for p in props if isinstance(p, dict) and isinstance(p.get("id"), str)
             and not p.get("retired")} if isinstance(props, list) else set()
    if isinstance(crosslist, list):
        valid.update(pid for pid in crosslist if isinstance(pid, str))
    seen = set()
    for i, link in enumerate(links):
        at = f"{where}: ref_roles[{i}]"
        required = {"key", "role", "locator", "scope"}
        if (not isinstance(link, dict) or set(link) - required - {"propositions"} or
                not all(isinstance(link.get(k), str) and link[k].strip() for k in required)):
            errors.append(f"{at}: supply key, role, locator, scope and optionally propositions")
            continue
        if link["key"] not in keys or link["role"] not in ROLES:
            errors.append(f"{at}: expected a listed ref key and a valid citation role")
        ids = link.get("propositions", [])
        if (not isinstance(ids, list) or ("propositions" in link and not ids) or
                not all(isinstance(p, str) and p in valid for p in ids) or len(set(ids)) != len(ids)):
            errors.append(f"{at}: invalid, repeated or unrelated proposition")
            continue
        token = (link["key"], link["role"], tuple(sorted(ids)))
        if token in seen:
            errors.append(f"{at}: duplicate citation role for the same scope")
        seen.add(token)
    return errors


def references(theory):
    return [dict(key=k, roles=[{field: value for field, value in link.items() if field != "key"}
                               for link in theory.get("ref_roles", []) if link["key"] == k])
            for k in theory.get("ref", [])]


def roles_for(theory, key, pid):
    """None excludes a link scoped only to other propositions. [] means unclassified."""
    roles = [link for link in theory.get("ref_roles", []) if link["key"] == key]
    if not roles:
        return []
    return sorted({link["role"] for link in roles
                   if "propositions" not in link or pid in link["propositions"]}) or None
