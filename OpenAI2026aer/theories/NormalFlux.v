(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The integral of the normal flux and the radial term R. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness InnerProductUP InnerProductLaws Bilinear
  FiniteCoordinates InnerCauchy.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors.
From OpenAI2026aer Require Import RadialProjection IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalFlux.
Variable R : realType.

(** Source for [aer_flux_ratio]: blueprint in:frequency,
    eq:in:normalfrequency. The square root is normalised by H. *)
Lemma aer_flux_ratio (R0 H F : R) :
  0 < H -> F^+2 <= R0*H -> `|F| <= Num.sqrt (R0/H)*H.
Proof.
move=> h0 bound.
have hn := lt0r_neq0 h0.
have eqn : R0*H = R0/H * H^+2.
  by rewrite expr2 mulrA divfK.
have lo : 0 <= R0.
  by rewrite -(ler_pM2r h0) mul0r; exact: (le_trans (sqr_ge0 F) bound).
have le := ler_wsqrtr bound.
have sign := divr_ge0 lo (ltW h0).
by rewrite sqrtr_sqr eqn (@sqrtrM R _ _ sign) sqrtr_sqr (ger0_norm (ltW h0)) in le.
Qed.

(** Source for [aer_normal_frequency_of_flux]: blueprint in:frequency,
    eq:in:normalfrequency. The coefficient of the square root is one. *)
Lemma aer_normal_frequency_of_flux (H R0 F E C r eta : R) :
  0 < H -> F^+2 <= R0*H ->
  `|E-F| <= C*r^+2*H + eta*E ->
  E/H <= Num.sqrt (R0/H) + C*r^+2 + eta*(E/H).
Proof.
move=> h0 bound err.
rewrite ler_pdivrMr // !mulrDl -[eta * _ * H]mulrA divfK ?gt_eqF //.
have le := le_trans (ler_norm _) (aer_flux_ratio h0 bound).
have er := le_trans (ler_norm _) err.
by lra.
Qed.

Variable n m : nat.
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

(** Source for [aer_normal_flux_integral]: blueprint in:frequency,
    eq:in:normalflux. The weight w includes the factor r to the
    power minus m and the radial weight psi. *)
Theorem aer_normal_flux_integral (T : X -> G) (v z : X -> V) (w rho : X -> R)
    (R0 H F : R) :
  ae [set x | 0 <= w x /\ (w x = 0 \/ B (z x) (v x) = 0)] ->
  int (fun x => w x * (rho x)^+2 * aer_radial_defect (T x) (v x)) R0 ->
  int (fun x => w x * (N (z x))^+2 * aer_radial_factor (T x) (v x)) H ->
  int (fun x => w x * rho x * B (z x) (P (T x) (v x))) F ->
  [ /\ 0 <= R0, 0 <= H, F^+2 <= R0*H & `|F| <= Num.sqrt (R0*H) ].
Proof.
move=> ae0 ri hi fi.
apply: (aer_integral_cauchy mm ri fi hi).
apply: (measure_almost_everywhere_mono mm _ ae0)=> x [wx normal].
split; first exact: (mulr_ge0 (mulr_ge0 wx (sqr_ge0 _))
  (andP (aer_radial_defect_bounds (T x) (v x))).1).
split; first exact: (mulr_ge0 (mulr_ge0 wx (sqr_ge0 _))
  (andP (aer_radial_factor_bounds (T x) (v x))).1).
case: normal=> [zero|perp]; first by rewrite zero !mul0r expr0n.
have pt := aer_normal_flux_square (T x) perp.
rewrite exprMn.
apply: (le_trans (ler_wpM2l (sqr_ge0 (w x*rho x)) pt)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End NormalFlux.
