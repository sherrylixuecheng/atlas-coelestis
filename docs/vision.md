<a id="english"></a>
<a id="chinese"></a>

# Atlas Coelestis · Where we came from, where we might go

[Research roadmap](../ROADMAP.md) · [Return to the atlas](../README.md)

> Our course is set for the stars and the open sea.

I often wonder how many lifetimes lie hidden in a grain of salt.

Someone waited in a darkroom for an image to appear. Someone else spent a lifetime studying the symmetries of crystals. Years later, a student opens a book and reads, in half a page, where those lives crossed. There is just enough room in the margin for a question.

I want Atlas Coelestis to be a book that others can keep writing. It has two ambitions, **to gather the work of those who came before us and to open new paths for those who follow.**

In the age of AI, I keep coming back to two questions.

> **Now that AI can solve problems at the frontiers of mathematics, how can we build an equally rigorous body of knowledge for the physical sciences that others can verify and build on?**
>
> **And how can we ensure that the next generation of scientists can still understand that knowledge and make discoveries of their own?**

## I · Recovering the paths behind us

I want to trace as much of the accumulated knowledge of the physical sciences as we can through papers, books and code. Who posed the question? Who proved the result? Who translated it, perhaps decades later, into a language a machine could check? Each deserves a place in the record.

**Our long-term aim is to formalize the existing theories of the physical sciences in Lean, one by one.** We begin with the theories already in the [catalogue](../catalog/), including those that have yet to acquire a single proof. Even a familiar textbook result deserves a full account.

A theory usually takes many propositions to express. We define its objects, spell out the physical assumptions and mathematical hypotheses, and separate the central claims into statements that can be checked individually. Where a formalization exists, we check its version and scope, reuse it where possible, and preserve authorship, provenance and licensing. Where a proof is missing, our own work begins with the first definition or lemma we need.

Take a finite-dimensional Hermitian operator. Can the energy expectation of a nonzero trial state fall below the smallest eigenvalue? If it cannot, does some state attain that bound? These questions have separate addresses in the atlas, [QM-02.1](../Coelestis/QuantumFoundations/Variational.lean#L26) and [QM-02.2](../Coelestis/QuantumFoundations/Variational.lean#L33). In infinite dimensions, is the infimum still attained? That question deserves its own hypotheses and proof.

## II · Sailing beyond the chart

When proofs from different fields sit side by side, new questions can emerge. Under what conditions do two papers written in different mathematical languages say the same thing? How much of a conclusion survives if we remove a familiar assumption?

I hope we will follow such questions to weaker hypotheses, more general theorems and counterexamples that overturn our intuitions. Perhaps one day a star will mark a proposition first conceived by someone reading this very chart.

We will distinguish conjectures, statements awaiting proof and checked proofs. A claim of novelty also calls for a search of the literature and a precise account of what the result adds. Lean can check a derivation. Questions of originality and physical adequacy take us back to the literature, to other scientists and to experiment.

## III · Leaving a path others can retrace

| Aim | What a reader should be able to check |
|---|---|
| Formalize established theories and develop new results | For a specified model, which central claims have Lean proofs, which hold only in special cases and what remains open? |
| Maintain an open database | Can a stable proposition ID lead back to the publication, authors, upstream revision and Lean declaration? Is the contribution a reuse, a wrapper, a generalization or an independent proof? |
| Map the connections | Does an edge record a direct proof reference, a scientific prerequisite or a shared concept? What assumptions and evidence support a claimed equivalence? |
| Teach and invite participation | Can a reader follow a bilingual explanation to the statement, see its limits and review status, and find a question to work on? |

We judge completeness **within an explicit scope**. The central claims in that scope need checkable proofs. A person must also compare the formal statements with their scientific sources. We track these two kinds of progress separately. A supporting lemma, a simulation or a citation can help with this work, but none suffices on its own.

<a id="learning-en"></a>
<a id="learning-zh"></a>

## IV · How does a young scientist learn to do research?

I sometimes worry that, one by one, we will hand AI the very tasks we once gave someone just starting out. Find the original paper. Work through a derivation. Figure out why two textbooks disagree by a minus sign. By the time we ask a young scientist to judge whether a result can be trusted, where will she have practised making that judgment?

I think of the student writing in the margin at the beginning of this page. Imagine she asks AI to explain the variational principle. The answer ends, “There is therefore a unique ground state.” She circles *unique*.

*I can see where you proved existence. Where did you prove uniqueness?*

She sets the answer aside and writes down a two-by-two zero matrix. With that Hamiltonian, two orthogonal unit vectors both attain the lowest energy, zero. She turns back to [QM-02.2](../Coelestis/QuantumFoundations/Variational.lean#L33). The theorem promises at least one state that attains the bound. Now she has a question of her own. What extra assumption would give her uniqueness? If two vectors differ only by an overall phase, how many physical states do they represent?

However many textbooks already contain that little example, I want her to have the pleasure of finding it for herself. And when she brings that sheet of paper to her adviser, I hope they give her time to talk them through it.

That is the room I want to leave for young scientists in this atlas. She might ask AI for a lead, follow a citation back to the original paper, check her argument in Lean and submit a correction, a counterexample or a new proof for review. When the next reader opens the revised page, I hope they will find her name there, along with enough of her reasoning to decide for themselves whether she was right.

The [roadmap](../ROADMAP.md) charts the territory, the [progress report](../README.md#evidence) records how far we have come, and the [contribution guide](../CONTRIBUTING.md) explains how to take the next step.

May the next reader recognize the handwriting of those who came before, and find a little space in the margin for their own.
