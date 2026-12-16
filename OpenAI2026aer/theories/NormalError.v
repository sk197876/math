(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The mean curvature term in the normal test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness InnerProductUP InnerProductLaws Bilinear
  FiniteCoordinates InnerCauchy.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors.
From OpenAI2026aer Require Import RadialProjection IntegralCauchy
  RadialKernel RadialWeights TiltBlock.
From OpenAI2026aer Require Import WeightComparison NormalFlux.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalError.
Variable R : realType.

(** Source for [aer_trace_coefficient]: blueprint ce:fit,
    eq:ce:normaltrace. *)
Definition aer_trace_coefficient (m k : R) := 1 + 2 * m*k^+2.

(** Source for [aer_trace_error]: blueprint in:frequency,
    eq:in:normalflux. Include the scalar product with mean
    curvature in the integral of the reference weight. *)
Lemma aer_trace_error (m k z h t a e q j f d r : R) :
  0 <= m -> 0 <= k -> 0 <= e -> 0 <= f ->
  (f <> 0 -> z <= d*r) -> `|q| <= h*z ->
  `|j-(e-q)| <= m*(2*(k*z)^+2) + 2*(k*z)*e ->
  a = z^+2 + h^+2 + t^+2 ->
  `|r^+2*(f*e) - r^+2*(f*j)| <=
    aer_trace_coefficient m k*(r^+2*(f*a)) + 2*k*(d*r)*(r^+2*(f*e)).
Proof.
move=> m0 k0 e0 f0 height curv trace ->.
case: (eqVneq f 0)=> [->|nz].
- by rewrite !mul0r !mulr0 subrr normr0 addr0.
have dz := height (elimT negP nz \o introT eqP).
have sm := ler_wpM2r e0 (ler_wpM2l (mulr_ge0 (ler0n R 2) k0) dz).
have hq : `|q| <= z^+2 + h^+2.
  apply: (le_trans curv).
  have := sqr_ge0 (z-h); have := sqr_ge0 z; have := sqr_ge0 h.
  by rewrite !expr2; nra.
have ak := mulr_ge0 (mulr_ge0 (ler0n R 2) m0) (sqr_ge0 k).
have large := mulr_ge0 ak (addr_ge0 (sqr_ge0 h) (sqr_ge0 t)).
have err : `|e-j| <= aer_trace_coefficient m k * (z^+2+h^+2+t^+2) + 2*k*(d*r)*e.
  have iden : e-j = q - (j-(e-q)) by ring.
  rewrite iden; apply: (le_trans (ler_normB _ _) _).
  apply: (le_trans (lerD hq trace)).
  rewrite /aer_trace_coefficient exprMn.
  have := sqr_ge0 t; nra.
rewrite -!mulrBr normrM (ger0_norm (sqr_ge0 r)) normrM (ger0_norm f0).
apply: (le_trans (ler_wpM2l (sqr_ge0 r) (ler_wpM2l f0 err))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

(** Source for [aer_integrated_trace_error]: blueprint in:frequency,
    eq:in:normalflux. The functions e, j and a include the
    normalisation, the weight phi and the factor r squared. *)
Theorem aer_integrated_trace_error (e j a : X -> R) (E F A C D : R) :
  int e E -> int j F -> int a A ->
  ae [set x | `|e x - j x| <= C*a x + D*e x] ->
  `|E-F| <= C*A + D*E.
Proof.
move=> ei fi ai pt.
exact: (aer_real_integral_bound_ae mm (real_total_integral_subtract mm ei fi)
  (real_total_integral_add mm (real_total_integral_scale mm C ai)
    (real_total_integral_scale mm D ei)) pt).
Qed.

(** Source for [aer_curvature_moment]: blueprint in:new-variables,
    eq:in:weightcomparison, last inequality. Apply the weighted
    curvature bound of Proposition 7.4 to the two curvature terms. *)
Theorem aer_curvature_moment (f z h t : X -> R) (F G A H E d r C : R) :
  int (fun x => f x * (z x)^+2) F ->
  int (fun x => f x * ((h x)^+2+(t x)^+2)) G ->
  int (fun x => r^+2 * (f x * ((z x)^+2 + (h x)^+2 + (t x)^+2))) A ->
  0 <= C -> G <= C*F -> F <= H + d^+2*E ->
  A <= (1+C)*r^+2*(H+d^+2*E).
Proof.
move=> fi gi ai c0 ge le.
have ae0 : ae [set x | r^+2 * (f x * ((z x)^+2 + (h x)^+2 + (t x)^+2)) <=
    r^+2 * (f x * (z x)^+2 + f x * ((h x)^+2+(t x)^+2))].
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
  by rewrite /= -mulrDr addrA.
apply: (le_trans (aer_real_integral_le_ae mm ai
  (real_total_integral_scale mm (r^+2) (real_total_integral_add mm fi gi)) ae0)).
rewrite [(1+C)*r^+2]mulrC -[leRHS]mulrA.
by rewrite ler_wpM2l ?sqr_ge0 // mulrDl mul1r lerD //; exact: le_trans ge (ler_wpM2l c0 le).
Qed.
(** Source for [aer_normal_error]: blueprint in:frequency,
    eq:in:normalflux. Keep the two contributions to the
    coefficient of E separate. *)
Lemma aer_normal_error (H E A F L C D d r : R) :
  0 <= L -> `|E-F| <= L*A + D*E ->
  A <= C*r^+2*(H + d^+2*E) ->
  `|E-F| <= L*C*r^+2*H + (L*C*r^+2*d^+2+D)*E.
Proof.
move=> l0 le al.
apply: (le_trans le).
apply: (le_trans (lerD (ler_wpM2l l0 al) (lexx _))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_normal_frequency_bound]: blueprint in:frequency,
    eq:in:normalfrequency. The flux and the trace have the same
    integral by stationarity. *)
Theorem aer_normal_frequency_bound (H E A F R0 L C D d r eta : R) :
  0 < H -> 0 <= E -> 0 <= L -> F^+2 <= R0*H ->
  `|E-F| <= L*A + D*E -> A <= C*r^+2*(H + d^+2*E) ->
  L*C*r^+2*d^+2+D <= eta ->
  E/H <= Num.sqrt (R0/H) + L*C*r^+2 + eta*(E/H).
Proof.
move=> h0 e0 l0 sq le al small.
apply: (aer_normal_frequency_of_flux h0 sq).
apply: (le_trans (aer_normal_error l0 le al)).
by rewrite lerD2l ler_wpM2r.
Qed.
End NormalError.
