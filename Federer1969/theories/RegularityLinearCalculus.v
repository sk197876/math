(** Federer (1969), 3.1.11, pp. 220–223, as used in 5.2.15, p. 558: the
    calculus of the first coordinate partials D_i used in the
    integration by parts of the proof of 5.2.15(8). For maps of class 1
    on an open subset U of R^m with values in inner product spaces:
    D_i commutes with bounded linear maps, is additive over finite
    sums, commutes with constant factors and obeys the product rule.
    For real functions the norm of the scalar inner product is the
    absolute value, so classes and differentials do not depend on the
    choice of either. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  Bilinear EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  HilbertFormCompactness ScalarInnerProduct
  RealNormUP NormDifferentialUP NormDifferentialArithmetic
  NormDifferentialFiniteCalculus NormDifferentialLocal
  NormDifferentialScalarProduct NormHigherCurveDerivativeUP NormClassOneUP
  NormRegularity CurrentMapDifferential RegularityStatement
  RegularityJetPartials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityScalarNorms.
Variables (R : realType) (V : lmodType R) (NV : V -> R).
Hypothesis hNV : is_real_norm NV.
Local Notation hS := (scalar_inner_productP R).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation GS := (@scalar_absolute_value_norm R).

Let scalar_norm_eq : inner_norm hS = (fun t : R^o => `|t|).
Proof. by apply: funext=> t; exact: scalar_inner_normE. Qed.

(** Source for [regularity_scalar_class]: Federer 1.10.6, pp. 48–49,
    and 3.1.11, p. 220: the length of the scalar inner product is the
    absolute value, so the classes of a real function agree. *)
Lemma regularity_scalar_class (U : set V) (f : V -> R^o) (j : nat) :
  norm_class hNV GSi U f j <-> norm_class hNV GS U f j.
Proof.
suff gen : forall (N : R^o -> R) (hN : is_real_norm N),
    N = (fun t : R^o => `|t|) ->
    (norm_class hNV hN U f j <-> norm_class hNV GS U f j).
  exact: gen scalar_norm_eq.
by move=> N hN eN; subst N; rewrite (Prop_irrelevance hN GS).
Qed.

(** Source for [regularity_scalar_differential]: Federer 1.10.6,
    pp. 48–49, and 3.1.1, p. 209: the differentials of a real function
    for the two norms agree. *)
Lemma regularity_scalar_differential (U : set V) (f : V -> R^o) a
    (L : Hom V R^o) :
  has_norm_differential NV (inner_norm hS) U f a L <->
  has_norm_differential NV (fun t : R^o => `|t|) U f a L.
Proof. by rewrite scalar_norm_eq. Qed.

(** Source for [regularity_scalar_bounded]: Federer 1.10.6, pp. 48–49,
    and 3.1.1, p. 209: bounded linearity of a real functional does not
    depend on the choice of either norm of R. *)
Lemma regularity_scalar_bounded (L : Hom V R^o) :
  norm_bounded_linear NV (inner_norm hS) L <->
  norm_bounded_linear NV (fun t : R^o => `|t|) L.
Proof. by rewrite scalar_norm_eq. Qed.
End RegularityScalarNorms.

Section RegularityLinearCalculus.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation hS := (scalar_inner_productP R).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [regularity_partial_hom]: Federer 3.1.1, p. 210, the
    differential of L o h is L o Dh for a bounded linear map L; hence
    D_i (L o h) = L (D_i h), 3.1.11, p. 223. *)
Lemma regularity_partial_hom (W1 W2 : lmodType R) (C1 : W1 -> W1 -> R)
    (C2 : W2 -> W2 -> R) (hC1 : is_inner_product C1)
    (hC2 : is_inner_product C2) (U : set X) (h : X -> W1) (L : Hom W1 W2)
    (i : 'I_m) a :
  norm_bounded_linear (inner_norm hC1) (inner_norm hC2) L ->
  norm_class GX (inner_norm_real_norm hC1) U h 1 -> U a ->
  regularity_partial hC2 U (fun y => L (h y)) [:: i] a =
    L (regularity_partial hC1 U h [:: i] a).
Proof.
move=> hL hh ha.
have [M [hM hMe]] := regularity_partial_first_class (leqnn 1) hh ha.
rewrite (regularity_partial_first i (norm_differential_postcompose GX hM hL)).
by rewrite hom_compE hMe.
Qed.

Variables (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation Dp := (regularity_partial hC).
Local Notation Ds := (regularity_partial hS).
Local Notation e := (@coordinate_basis R m).

(** Source for [regularity_inner_functional]: Federer 1.7.1, p. 28,
    the linear functional s |-> s . w of an inner product space. *)
Definition regularity_inner_functional (w : W) : Hom W R^o.
Proof.
apply: (@HomMap R W R^o (fun s => C s w)); apply/asboolP=> a s t.
by rewrite (bilDl (inner_bilinear hC)) (bilZl (inner_bilinear hC)).
Defined.

(** Source for [regularity_inner_functional_bounded]: Federer 1.7.1,
    p. 28, the Cauchy inequality |s . w| <= |s| |w|. *)
Lemma regularity_inner_functional_bounded (w : W) :
  norm_bounded_linear NW (inner_norm hS) (regularity_inner_functional w).
Proof.
exists (NW w); split; first exact: inner_norm_nonnegative.
move=> s; rewrite scalar_inner_normE mulrC.
exact: (inner_cauchy hC s w).
Qed.

(** Source for [regularity_partial_sum]: Federer 3.1.1, p. 210, the
    differential of a finite sum is the sum of the differentials;
    hence D_i is additive, 3.1.11, p. 223. *)
Lemma regularity_partial_sum (I : finType) (U : set X) (f : I -> X -> W)
    (i : 'I_m) a :
  (forall y, U y -> norm_domain_interior NX U y) ->
  (forall q, norm_class GX GW U (f q) 1) -> U a ->
  Dp U (fun y => \sum_q f q y) [:: i] a = \sum_q Dp U (f q) [:: i] a.
Proof.
move=> hU hf ha.
have hex q : exists M : Hom X W, has_norm_differential NX NW U (f q) a M /\
    forall l, Dp U (f q) [:: l] a = M (e l).
  exact: regularity_partial_first_class (leqnn 1) (hf q) ha.
have [M hM] := choice hex.
have hsum := @norm_differential_finite_sum R X W NX NW GX GW U a I predT f M
  (hU a ha) (fun q _ => (hM q).1).
have hsum' : has_norm_differential NX NW U (fun y => \sum_q f q y) a
    (\sum_q M q).
  apply: (norm_differential_domain_agreement GX _ hsum)=> x _.
  by elim/big_rec2: _=> [|q c g _ <-].
rewrite (regularity_partial_first i hsum').
have -> : (\sum_q M q) (e i) = \sum_q M q (e i).
  by elim/big_rec2: _=> [|q c g _ <-]; rewrite ?hom_addE ?hom_zeroE.
by apply: eq_bigr=> q _; rewrite (hM q).2.
Qed.

(** Source for [regularity_partial_scale]: Federer 3.1.1, p. 210:
    D_i (c h) = c D_i h for a constant c. *)
Lemma regularity_partial_scale (U : set X) (h : X -> W) (c : R) (i : 'I_m)
    a :
  norm_class GX GW U h 1 -> U a ->
  Dp U (fun y => c *: h y) [:: i] a = c *: Dp U h [:: i] a.
Proof.
move=> hh ha.
have [M [hM hMe]] := regularity_partial_first_class (leqnn 1) hh ha.
rewrite (regularity_partial_first i (norm_differential_scale GX GW c hM)).
by rewrite hom_scaleE hMe.
Qed.

(** Source for [regularity_partial_product]: the product rule of
    Federer 3.1.11, pp. 220–222: D_i (u h) = D_i u h + u D_i h. *)
Lemma regularity_partial_product (U : set X) (u : X -> R^o) (h : X -> W)
    (i : 'I_m) a :
  norm_class GX GSi U u 1 -> norm_class GX GW U h 1 -> U a ->
  Dp U (fun y => u y *: h y) [:: i] a =
    Ds U u [:: i] a *: h a + u a *: Dp U h [:: i] a.
Proof.
move=> hu hh ha.
have [Lu [hLu hLue]] := regularity_partial_first_class (leqnn 1) hu ha.
have [M [hM hMe]] := regularity_partial_first_class (leqnn 1) hh ha.
have hLu' : has_norm_differential NX (fun t : R^o => `|t|) U u a Lu.
  exact/regularity_scalar_differential.
have hP := norm_differential_scalar_product GX GW hLu' hM.
rewrite (regularity_partial_first i hP) /scalar_vector_product_linear_term.
by rewrite hom_addE hom_compE hom_scaleE hLue hMe.
Qed.
End RegularityLinearCalculus.
