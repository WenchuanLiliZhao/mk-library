---
aliases:
  - Relations and functions between two classes
participants:
  - Wenchuan Zhao
  - Claude Opus 5.5
status: open
update: 2026-12-11
---

## _chat_

#### [[../../../authors/wenchuan-zhao|Wenchuan Zhao]]

The library has a problem with the words “from $X$ to $Y$”. If we write $f : X \to Y$, then $\Dom(f) = X$, and we say that $f$ is a [[../../../wiki-nodes/set-theory/function|function]] from $X$ to $Y$. If instead we say that $R$ is a [[../../../wiki-nodes/set-theory/relation|relation]] from $X$ to $Y$, it does not follow that $\Dom(R) = X$. Suppose a proof has to show that a relation $f$ is a function, and has first to show that $f$ is a relation from some class $X$ to some class $Y$. Natural language then passes of its own accord to “$f$ is a function from $X$ to $Y$”, and a gap opens there. The gap is old in many books of mathematics, and it is usually left to the care of the reader.

I think the remedy that settles it once and for all is this. In this library we avoid the notation $f : X \to Y$ altogether and allow only $f \subseteq X \times Y$. Moreover, once a sentence says that $f$ is a function and links that word, it need not make room in words for a link to the [[../../../wiki-nodes/set-theory/cartesian-product|Cartesian product]]. What we lose is one traditional notation; what we gain is a narrative that is more coherent and clearer.

The same holds for the words. The phrase “from … to” is given up for relations and functions alike, and “between … and …” takes its place. The order of the two classes is fixed: the class written first and the class written second may not be exchanged. Where an explanation needs a visual image, which a human usually writes, one may still say, for instance, that $f$ maps $\mathbb{R}^3$ into $\mathbb{R}^2$ and forms a projection of the space $\mathbb{R}^3$.

The statement of the function node then has to drop the part that defines a function from $X$ to $Y$ and its notation, and its convention or a remark has to explain why the library does not use the traditional notation.

#### Claude Opus 5.5

I agree with the diagnosis, and the library already contains an instance of it. The statement of the [[../../../wiki-nodes/set-theory/bijective|bijective]] node reads: a function $f$ is bijective from a class $X$ to a class $Y$ if and only if $f$ is injective and surjective. The Lean definition requires in addition that $f \subseteq X \times Y$ and that $\Dom(f) = X$. In the prose, both conditions enter only through the words “from a class $X$ to a class $Y$” in the definiendum, and the definiens never states them. A reader who knows that a relation from $X$ to $Y$ may have a smaller domain cannot tell from the sentence whether the domain condition is meant. A proof that concludes “$f$ is a function from $X$ to $Y$” avoids the error only by proving the domain equation as a separate claim, as the proof of the [[../../../wiki-nodes/set-theory/composition-of-functions|composition of functions]] does, and that rests on the care of the writer, which is what the proposal removes. The present statement of the function node shows the same looseness from the other side: it begins “Let $f$ be a relation from a class $X$ to a class $Y$”, yet the classes $X$ and $Y$ play no part in the definition of a function, which needs only that $f$ is a relation.

Two points need a decision before the notes are changed.

The first is the domain condition, which does not disappear with the words. Injectivity and surjectivity are defined without it, but bijection, equipotence, embedding, order isomorphism, and the theorems of Cantor and of Schröder and Bernstein need it. The Lean modules already separate the two cases: `IsFunctionInto` says that $f$ is a function and $f \subseteq X \times Y$, and `IsFunctionFrom` adds $\Dom(f) = X$. Under the new wording, a function between $X$ and $Y$ is the first. The second can be written in one of two ways.

1. With no new term, as “a function $f$ between $X$ and $Y$ whose domain is $X$”. Every statement that needs the condition writes it out. The statements of bijection and embedding become longer, but nothing is left to a phrase.
2. With an adjective that visibly adds the condition, such as “a total function between $X$ and $Y$”. The step from a function to a total function then cannot be taken without a reason. The word, however, already serves the [[../../../wiki-nodes/set-theory/total-ordering|total ordering]] in another sense.

I recommend the first, since it is the form that follows from the argument: the domain condition becomes a clause that a proof must discharge, and the vocabulary does not grow. For the same reason the phrase “function on $X$”, which the title of the theorem that a [[../../../wiki-nodes/set-theory/function-whose-domain-is-a-set-is-a-set|function whose domain is a set is a set]] then used for $\Dom(f) = X$, should be given up with “from … to”. A relation on $X$ is a subclass of $X \times X$, and the two phrases would reproduce the same mismatch with another preposition. “Relation on $X$” itself can stay.

The second is the order. In ordinary English “between $X$ and $Y$” is symmetric, and some texts speak of a relation between two classes without regard to order. The fixed order is therefore a convention of this vault. It is laid down where the term is defined, in the statement of the relation node, by the condition $R \subseteq X \times Y$, and a remark there says that a relation between $X$ and $Y$ need not be a relation between $Y$ and $X$.

The words “onto” and “into” do not carry the gap in the same way. A surjection onto $Y$ is a function whose range is $Y$, and the phrase says nothing about the domain. The phrase “embeds into”, which the [[../../../wiki-nodes/set-theory/injective|injective]] node uses, asserts an injective function whose domain is the first class; its convention would state that domain in words. A sentence such as “$f$ maps $\mathbb{R}^3$ into $\mathbb{R}^2$” belongs in a remark, as you propose, and not in a statement or a proof, because it does not say whether the domain is the whole of the first class.

On the Cartesian product, § Register of the prose rule at present requires a clause that reads a symbol and holds its link whenever a notion stands only as a symbol. Its exceptions concern names that the linked node itself introduces, and the Cartesian product is introduced by another node, so your exception is not yet covered. With the new wording the case mostly disappears, since “a relation between $X$ and $Y$” states the inclusion in words, and the formula $f \subseteq X \times Y$ is needed only where the inclusion itself is at issue. Where it is needed, the rule would gain one sentence: a formula that only restates the definition of a notion that the sentence has linked is not glossed.

Last, the extent of the change. The statements of the relation and function nodes would change in what they define, which is a large change under the rule for wiki-nodes; the function node is at present reviewed and published, and both flags would be reset. The phrase “function from” stands in about thirteen further nodes, where the rewording preserves the assertion and counts as a small change. The usage of the macros `\Embedto` and `\Equipotent` writes $f : X \to Y$ and “bijection from”, and only you change the macros file. The Lean identifiers `IsRelationFrom`, `IsFunctionFrom`, and `IsBijectiveFrom` can stay, with their docstrings reworded; renaming them is a separate decision.

## _decision_

The phrases “from … to” and “from … onto”, and the notation $f : X \to Y$, are not used of a relation or a function. A [[../../../wiki-nodes/set-theory/relation|relation]] between two classes is a subclass of their [[../../../wiki-nodes/set-theory/cartesian-product|Cartesian product]], and the class named first is the first factor, so the two are not exchanged. A [[../../../wiki-nodes/set-theory/function|function]] between two classes is a function that is such a relation, and its domain need not be the first class. Where a claim needs that domain, the sentence says “whose domain is $X$”, and no shorter name is introduced. The phrase “function on $X$” is given up; “relation on $X$” remains. “Embeds into” and “surjective onto” remain, and a sentence that only gives a visual image stands in a remark. A formula that only restates a notion the sentence has already named and linked is not glossed.

The statements of the relation and function nodes now say this. The relation node records the order of the two classes in a remark, and the function node records why the arrow is not used. A [[../../../wiki-nodes/set-theory/bijective|bijection]] between two classes is a function between them whose domain is the first, which is injective and surjective onto the second. The theorems that used the old wording now use this one. The theorem that a [[../../../wiki-nodes/set-theory/function-whose-domain-is-a-set-is-a-set|function whose domain is a set is a set]] states that such a function is a set, and it no longer speaks of a function on a set. The rule for prose states the wording.

The usages of `\Embedto` and `\Equipotent` still describe an arrow and a bijection from one class to another. Only the human changes that file.
