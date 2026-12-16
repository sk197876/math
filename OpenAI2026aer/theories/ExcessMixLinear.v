(** OpenAI (2026), Section 5.3.
    The derivative of the vector height multiplier. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.

From Allard Require Import AllardHomInnerProduct.
From OpenAI2026aer Require Import HeightCalculus ExcessMix
  ExcessMixVector.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMixLinear.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom E R^o).
Local Notation T := (Hom E E).
Local Notation mix := (@aer_excess_mix R).
Variables (a b : R) (x y : E) (D : E -> E).
Local Notation u := (a/(a+b)).
Local Notation v := (b/(a+b)).
Local Notation Z := (@aer_excess_mix_difference R n a b x y).
Local Notation correction w := ((4/(a+b)*B Z w) *: Z).

(** Source for [aer_excess_mix_linear]: blueprint ex:new-multipliers.
    The second vector is displacement from one well
    and hence has the identity as derivative. *)
Definition aer_excess_mix_linear (w : E) :=
  v^+2 *: D w + u^+2 *: w - correction w.

Local Notation L := aer_excess_mix_linear.
Hypotheses (an : 0 <= a) (bn : 0 <= b) (pos : 0 < a+b).

(** Source for [aer_excess_mix_linear_rule]: blueprint
    eq:ex:multiplier-bounds. Combine the two differentiated
    coefficients into a rank-one operator. *)
Lemma aer_excess_mix_linear_rule (w : E) (p q : R) :
    p = (2*B x w-u*(2*B x w+2*B y w))/(a+b) ->
    q = (2*B y w-v*(2*B x w+2*B y w))/(a+b) ->
    (q*v+v*q) *: x + v^+2 *: D w + ((p*u+u* p) *: y + u^+2 *: w)
      = L w.
Proof.
move=> -> ->.
have [_ _ sum _ _] := @aer_excess_mix_pair R a b an bn pos.
have eqv : v = 1-u by apply/eqP; rewrite eq_le; apply/andP; split; lra.
have dot : B Z w = v*B x w-u*B y w.
  by rewrite /aer_excess_mix_difference (bilBl (inner_bilinear hB)) !(inner_scalel hB).
rewrite addrACA /aer_excess_mix_linear addrC.
congr (_+_).
rewrite dot /aer_excess_mix_difference scalerBr !scalerA opprB addrC -scaleNr.
by rewrite eqv; congr (_+_); congr (_ *: _); ring.
Qed.

Hypotheses (ax : N x^+2 <= a) (by0 : N y^+2 <= b).

(** Source for [aer_excess_mix_linear_error]: blueprint
    eq:ex:multiplier-bounds. Each contribution from an
    exterior well has the factor uv. *)
Theorem aer_excess_mix_linear_error (w : E) :
    N (L w-w) <= v^+2*N (D w-w)+10*(u*v)*N w.
Proof.
have [/andP[un _] /andP[vn _] sum _ _] := @aer_excess_mix_pair R a b an bn pos.
have eqn : u^+2-1 = -(v^+2+2*(u*v)).
  by have h := congr1 (fun t => t^+2) sum; apply/eqP; rewrite eq_le; apply/andP; split; nra.
have step : v^+2 *: D w + u^+2 *: w - w =
    v^+2 *: (D w-w) - (2*(u*v)) *: w.
  have sub : u^+2 *: w-w = (u^+2-1) *: w by rewrite scalerBl scale1r.
  rewrite -addrA sub eqn scaleNr scalerDl scalerBr.
  by rewrite opprD addrA.
rewrite /aer_excess_mix_linear addrAC step.
have le := inner_norm_triangle hB (v^+2 *: (D w-w)) (-((2*(u*v)) *: w)).
rewrite inner_normN !inner_normZ (ger0_norm (sqr_ge0 _))
  (ger0_norm (mulr_ge0 (ler0n R 2) (mulr_ge0 un vn))) in le.
have high := @aer_excess_mix_correction R n a b x y an bn pos ax by0 w.
apply: (le_trans (inner_norm_triangle hB _ _)).
rewrite inner_normN.
apply: (le_trans (lerD le high)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_excess_mix_linear_bounds]: blueprint
    eq:ex:multiplier-bounds. The first estimate is uniform
    in the number of wells. The last two distinguish
    the old wells from the new one. *)
Theorem aer_excess_mix_linear_bounds (w : E) :
    N (D w-w) <= 5*N w ->
    [ /\ N (L w-w) <= 5*N w, N (L w-w) <= 10*v*N w &
      N (L w-w) <= N (D w-w)+10*u*N w ].
Proof.
move=> low.
have [/andP[un u1] /andP[vn v1] sum _ _] := @aer_excess_mix_pair R a b an bn pos.
have le := aer_excess_mix_linear_error w.
have high := le_trans le (lerD (ler_wpM2l (sqr_ge0 v) low) (lexx _)).
have nw := inner_norm_nonnegative hB w.
have sq := congr1 (fun t => t^+2) sum.
have cap : 5*v^+2+10*(u*v) <= 5 by have := sqr_ge0 u; nra.
have cap0 : 5*v^+2+10*(u*v) <= 10*v by have := sqr_ge0 v;
  have := congr1 (fun t => v*t) sum; nra.
split.
- by apply: (le_trans high); have := ler_wpM2r nw cap; nra.
- by apply: (le_trans high); have := ler_wpM2r nw cap0; nra.
apply: (le_trans le); apply: lerD.
- exact (ler_piMl (inner_norm_nonnegative hB _) (exprn_ile1 2 vn v1)).
exact (ler_wpM2r nw (ler_wpM2l (ler0n R 10) (ler_piMr un v1))).
Qed.
End ExcessMixLinear.
