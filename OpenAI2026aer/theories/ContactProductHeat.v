(** OpenAI (2026), Lemma 4.1. The product of n copies
    of the scalar heat kernel, multiplied by a constant,
    satisfies the heat equation in n dimensions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology EuclideanCoordinateTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential
  ContactHeat ContactProducts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ProductHeat.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation e := (@coordinate_basis R n).
Local Notation der := (@has_real_curve_derivative R).
Local Notation omit := (@aer_contact_omit R n).
Variable c : R.
Variable f : line * line -> line.

(** Source for [aer_contact_product]: blueprint ct:new-periodised.
    Insert the normalisation c only once. *)
Definition aer_contact_product (y : X * line) : line :=
  c * \prod_i f (y.1 i,y.2).

(** Source for [aer_contact_factor_change]: blueprint ct:new-periodised.
    A derivative in coordinate i changes only factor i. *)
Definition aer_contact_factor_change (g : line * line -> line)
    (i : 'I_n) (y : X * line) : line :=
  c * (g (y.1 i,y.2) * omit (fun j => f (y.1 j,y.2)) i).

Local Notation P := aer_contact_product.
Local Notation C := aer_contact_factor_change.

Local Lemma coordinate (g : line * line -> line) (i : 'I_n) :
    continuous g -> continuous (fun y : X * line => g (y.1 i,y.2)).
Proof.
move=> cg.
apply: (@aer_contact_pair line line line (X * line)%type
  g (fun p => p.1 i) snd cg _ (@second_projection_continuous X line)).
move=> y; exact (@continuous_comp (X * line)%type X line fst
  (fun x => x i) y (@first_projection_continuous X line y)
  (@euclidean_coordinate_continuous R n i y.1)).
Qed.

Hypothesis cf : continuous f.

(** Source for [aer_contact_product_continuous]: blueprint ct:new-periodised.
    A finite product preserves continuity. *)
Lemma aer_contact_product_continuous : continuous P.
Proof.
have cp : continuous (fun y : X * line => (\prod_i f (y.1 i,y.2) : R^o)).
  apply: continuous_big; first exact: mul_continuous.
  move=> i _; exact (@coordinate f i cf).
move=> y; exact (@continuousM R (X * line)%type (fun _ => c) _ y
  (@cst_continuous (X * line)%type line c y) (cp y)).
Qed.

(** Source for [aer_contact_change_continuous]: blueprint ct:new-periodised.
    Replacing one factor by a continuous function preserves
    joint continuity of the product. *)
Lemma aer_contact_change_continuous (g : line * line -> line) i :
    continuous g -> continuous (C g i).
Proof.
move=> cg.
have cp : continuous (fun y : X * line =>
    (omit (fun j => f (y.1 j,y.2)) i : R^o)).
  rewrite /omit; apply: continuous_big; first exact: mul_continuous.
  move=> j _; case: (j == i); first exact: cst_continuous.
  exact (@coordinate f j cf).
move=> y; apply: (@continuousM R (X * line)%type (fun _ => c)
  (fun y => g (y.1 i,y.2) * omit (fun j => f (y.1 j,y.2)) i) y).
- exact (@cst_continuous (X * line)%type line c y).
- exact (@continuousM R (X * line)%type _ _ y
    (@coordinate g i cg y) (cp y)).
Qed.

Local Lemma axis (u v : line * line -> line) (i : 'I_n) (x : X) (s t : R) :
    (forall y, der (fun r => u (r,s)) y (v (y,s))) ->
    der (fun h => C u i (x + h *: e i,s)) t (C v i (x + t *: e i,s)).
Proof.
move=> diff.
pose M := omit (fun j => f (x j,s)) i.
have eq (g : line * line -> line) h :
    C g i (x+h *: e i,s) = (c*M) * g (x i+h,s).
  have coord j : (x+h *: e i) j = x j + h * (if j == i then 1 else 0).
    by rewrite /coordinate_basis !ffunE.
  have same : omit (fun j => f ((x+h *: e i) j,s)) i = M.
    rewrite /M /omit; apply: eq_bigr=> j _.
    case: ifP=> ne; first by [].
    by rewrite coord ne mulr0 addr0.
  rewrite /C /= same coord eqxx mulr1; ring.
have e' : (fun h => C u i (x+h *: e i,s)) =
    (fun h => (c*M)*u (x i+h,s)).
  by apply: funext=> h; exact (eq u h).
rewrite e' eq; apply: real_curve_derivative_scale.
move=> eps ep; have [r [rp bound]] := diff (x i+t) eps ep.
exists r; split; first exact rp.
by move=> h hh; rewrite addrA; exact (bound h hh).
Qed.

(** Source for [aer_contact_product_heat]: blueprint ct:new-periodised.
    In the derivative in scale one differentiates a single
    factor in each term. The resulting sum is s times the
    spatial Laplacian. *)
Theorem aer_contact_product_heat (a : R) (p q : line * line -> line) :
    continuous p -> continuous q ->
    (forall x s, der (fun t => f (t,s)) x (p (x,s))) ->
    (forall x s, der (fun t => p (t,s)) x (q (x,s))) ->
    (forall x s, a <= s -> der (fun t => f (x,t)) s (s * q (x,s))) ->
    @aer_contact_heat R n a P (C p) (C q).
Proof.
move=> cp cq dx dxx dt.
constructor.
- exact aer_contact_product_continuous.
- move=> i; exact (@aer_contact_change_continuous p i cp).
- move=> i; exact (@aer_contact_change_continuous q i cq).
- move=> i x s t.
  have eq : P = C f i.
    by apply: funext=> y; rewrite /P /C (@aer_contact_omit_product R n _ i).
  rewrite eq; exact (@axis f p i x s t (fun y => dx y s)).
- move=> i x s t; exact (@axis p q i x s t (fun y => dxx y s)).
- move=> x s as'.
  have der' := @aer_contact_product_derivative R n (fun i t => f (x i,t)) s
    (fun i => s * q (x i,s)) (fun i => dt (x i) s as').
  have h := real_curve_derivative_scale c der'.
  have eq : c * \sum_i s * q (x i,s) * omit (fun j => f (x j,s)) i =
      s * \sum_i C q i (x,s).
    rewrite !mulr_sumr; apply: eq_bigr=> i _; rewrite /C /=; ring.
  by rewrite eq in h.
Qed.
End ProductHeat.
