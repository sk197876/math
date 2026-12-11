(** Federer (1969), 4.1.28, p. 385:
    every positive-dimensional integral polyhedral chain
    is a finite sum of oriented simplexes with
    unsigned coefficients. Integer multiplicities are repeated
    terms and signs are included in orientations. This
    is a property of the original generated subgroup,
    proved from its independent least-subgroup laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces TopologicalGroupUP GeneratedAdditiveSubgroupUP
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PositiveSimplexGenerators.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PositiveSimplexSums.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Variable U : set (R_n R n).
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable K : smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) U.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Gen := (@polyhedral_simplex_generators R h2 n m U hU K).

(** Source for [is_finite_unsigned_simplex_sum]: the finite
    oriented simplex sum in the proof of 4.1.28,
    p. 385. Each term retains its full hull
    in the original K; no selected word construction
    or real scalar span replaces integral generation. *)
Definition is_finite_unsigned_simplex_sum (P : C) : Prop :=
  exists s : seq C, (forall Q, Q \in s -> Gen Q) /\ \sum_(Q <- s) Q = P.

(** Source for [finite_unsigned_simplex_sum_zero]: the empty
    sum supplies the zero endpoint in 4.1.28, p. 385. *)
Lemma finite_unsigned_simplex_sum_zero : is_finite_unsigned_simplex_sum (0:C).
Proof.
exists [::]; split; last by rewrite big_nil.
by move=> Q; rewrite in_nil.
Qed.

(** Source for [finite_unsigned_simplex_sum_generator]: a
    single admissible simplex is the one-term unsigned
    sum used in 4.1.28, p. 385. *)
Lemma finite_unsigned_simplex_sum_generator (P : C) :
  Gen P -> is_finite_unsigned_simplex_sum P.
Proof.
move=> hP; exists [:: P]; split.
- move=> Q; rewrite mem_seq1=> /eqP ->; exact: hP.
- by rewrite big_cons big_nil addr0.
Qed.

(** Source for [finite_unsigned_simplex_sum_add]: concatenate
    the finite oriented families in the proof of
    4.1.28, p. 385. Multiplicities are retained. *)
Lemma finite_unsigned_simplex_sum_add (P Q : C) :
  is_finite_unsigned_simplex_sum P -> is_finite_unsigned_simplex_sum Q ->
  is_finite_unsigned_simplex_sum (P+Q).
Proof.
move=> [s [hS hP]] [t [hT hQ]].
exists (s++t); split.
- move=> V; rewrite mem_cat=> /orP [hV|hV];
    [exact: (@hS V hV)|exact: (@hT V hV)].
- by rewrite big_cat hP hQ.
Qed.

(** Source for [finite_unsigned_simplex_sum_opposite]: for
    m>0 the sign of every term is put into
    its orientation by 4.1.11, p. 366, as used
    in 4.1.28, p. 385. This step is not
    asserted for the singleton source R^0. *)
Lemma finite_unsigned_simplex_sum_opposite (P : C) :
  (0<m)%N -> is_finite_unsigned_simplex_sum P ->
  is_finite_unsigned_simplex_sum (-P).
Proof.
move=> hM [s [hS hP]].
exists [seq -Q | Q <- s]; split.
- move=> Q /mapP [V hV hEqual]; rewrite hEqual.
  exact: (@positive_polyhedral_generator_opposite R h2 n m U hU K V hM (@hS V hV)).
- have hNegSum : \sum_(Q <- [seq -V | V <- s]) Q = -\sum_(Q <- s) Q.
    clear hS hP.
    elim: s=> [|V s ih]; first by rewrite !big_nil oppr0.
    by rewrite /= !big_cons ih opprD.
  by rewrite hNegSum hP.
Qed.

(** Source for [integral_polyhedral_positive_simplex_sum_exists]:
    integral generation gives the finite oriented cube
    family invoked in 4.1.28, p. 385. Only the
    original least-subgroup laws are used; the chosen
    implementation of generation stays hidden. *)
Theorem integral_polyhedral_positive_simplex_sum_exists (P : C) :
  (0<m)%N -> @integral_polyhedral_current_class R h2 n m U hU K P ->
  is_finite_unsigned_simplex_sum P.
Proof.
move=> hM hP.
have hClosed : is_subgroup (fun T S : C => T+S) (fun T => -T) 0
    is_finite_unsigned_simplex_sum.
  constructor.
  - exact: finite_unsigned_simplex_sum_zero.
  - move=> T S hT hS; exact: (@finite_unsigned_simplex_sum_add T S hT hS).
  - move=> T hT; exact: (@finite_unsigned_simplex_sum_opposite T hM hT).
have hContains : Gen `<=` is_finite_unsigned_simplex_sum.
  move=> T hT; exact: (@finite_unsigned_simplex_sum_generator T hT).
have hGenerated := @integral_polyhedral_current_class_laws R h2 n m U hU K.
exact: (generated_additive_subgroup_least hGenerated hClosed hContains hP).
Qed.
End PositiveSimplexSums.
