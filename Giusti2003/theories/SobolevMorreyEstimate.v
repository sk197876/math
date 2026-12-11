(** Giusti (2003), Theorem 3.8, equations (3.15)–(3.16).
    The common lens compares the two ball integrals and gives
    the Hölder bound from the actual gradient Lp norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormClassZeroTopology
  Hom EuclideanBallVolume ClassOneWeakHarmonic MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic EllipticGradientTestBound
  FiniteMeasureBoundedNorm TotalScalarCutoff RestrictedTotalLone RealPower ConjugateExponents CoveringFamilyUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From Giusti2003 Require Import SobolevMorreyGeometry SobolevMorreyPowerFactor SobolevMorreyBallDifference.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyEstimate.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variable p : R.
Hypotheses (hp : 1 < p) (hmp : m%:R < p).
Local Notation gamma := (1-m%:R/p).
Local Notation q := (finite_conjugate_exponent p).
Variable u : E -> R^o.
Variable D : E -> Hom X R^o.
Variable g : E -> R^o.
Hypotheses (hU : is_norm_class_one_field NX NS setT u D)
  (hG : norm_class_zero NX NS setT g) (hg : total_scalar_lp Leb p%:E g)
  (hNonnegative : forall y, 0 <= g y) (hGrad : forall y w, `|D y w| <= g y*NX w).
Local Notation G := (finite_total_scalar_lp_norm Leb p%:E g).
Local Notation C := (((2:R)^+m.+1*real_power omega (-p^-1))/gamma).

Theorem giusti_3_8_morrey_oscillation x y : `|u x-u y| <= C*G*real_power (NX (x-y)) gamma.
Proof.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hGamma : 0 < gamma by rewrite subr_gt0 ltr_pdivrMr // mul1r.
have hOmega := (@euclidean_unit_ball_volumeE R m).2.
have hC : 0 <= C.
  apply: divr_ge0 (ltW hGamma).
  apply: mulr_ge0 (real_power_nonnegative _ _).
  by rewrite exprn_ge0 // ler0n.
have hGn := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hLeb p%:E) hg.
case: (eqVneq x y)=> [->|hXY].
- rewrite subrr normr0.
  exact: mulr_ge0 (mulr_ge0 hC hGn) (real_power_nonnegative _ _).
pose d := NX (x-y).
have hd0 : 0 <= d := inner_norm_nonnegative hX _.
have hd : 0 < d.
  rewrite lt_neqAle eq_sym hd0 andbT; apply/eqP=> he.
  have he0 : (x-y)==0 by rewrite -(inner_norm_eq0 hX) -/d he.
  by rewrite subr_eq0 (negbTE hXY) in he0.
pose A := metric_open_ball x d.
pose B := metric_open_ball y d.
pose S := A `&` B.
pose alpha := `|u x-u y|.
pose c := d*(real_power (omega*d^+m) q^-1*G)/gamma.
have [a [ha hA]] := @giusti_3_8_ball_difference_integral R m p hp hmp u D g hU hG hg hNonnegative hGrad x d hd.
have [b [hb hB]] := @giusti_3_8_ball_difference_integral R m p hp hmp u D g hU hG hg hNonnegative hGrad y d hd.
have hAM := @elliptic_open_ball_measurable R m x d.
have hBM := @elliptic_open_ball_measurable R m y d.
have hSM := @measure_measurable_intersection R E Leb hLeb A B hAM hBM.
have hSmall := @giusti_3_8_ball_intersection_volume R m x y d hd (lexx _).
have hFinite : Leb S \is a fin_num.
  have h := @measure_mono R E Leb hLeb S A (fun _ hz => hz.1).
  rewrite /A (@elliptic_open_ball_measure R m x d hd) in h.
  rewrite (ge0_fin_numE (measure_nonnegative hLeb _)); exact: le_lt_trans h (ltry _).
pose s := fine (Leb S).
have hS : Leb S=s%:E by rewrite /s fineK.
have hMuS : measure_restrict Leb S setT=s%:E by rewrite /measure_restrict setIT.
have hConst := @finite_measure_constant_integral R E (measure_restrict Leb S)
  (measure_restrict_is_measure hLeb S) s alpha hMuS.
have hConst0 : is_measure_integral (measure_restrict Leb S) (real_total_integrand (fun _ => alpha)) (alpha*s)%:E.
  apply: (measure_integral_graph_equivalent _ hConst)=> z w.
  by rewrite real_total_integrand_graph.
have hLeft := (@restricted_real_integral_cutoff_iff R E Leb hLeb S _ _ hSM).1 hConst0.
have hRa := (@restricted_real_integral_cutoff_iff R E Leb hLeb A _ _ hAM).1 ha.
have hRb := (@restricted_real_integral_cutoff_iff R E Leb hLeb B _ _ hBM).1 hb.
have hRight := real_total_integral_add hLeb hRa hRb.
have hCompare : alpha*s <= a+b.
  apply: (@elliptic_total_integral_le R E Leb hLeb _ _ _ _ hLeft hRight)=> z.
  case: (pselect (S z))=> hz.
  - rewrite (total_scalar_cutoff_on _ hz) (total_scalar_cutoff_on _ hz.1) (total_scalar_cutoff_on _ hz.2).
    have e : u x-u y=(u x-u z)+(u z-u y) by ring.
    by rewrite /alpha e -[u y-u z]opprB normrN ler_normD.
  rewrite (total_scalar_cutoff_off _ hz).
  apply: addr_ge0.
  - case: (pselect (A z))=> hzA; first by rewrite (total_scalar_cutoff_on _ hzA) normr_ge0.
    by rewrite (total_scalar_cutoff_off _ hzA).
  case: (pselect (B z))=> hzB; first by rewrite (total_scalar_cutoff_on _ hzB) normr_ge0.
  by rewrite (total_scalar_cutoff_off _ hzB).
change (is_true ((omega*(d/2)^+m)%:E <= Leb S)%E) in hSmall.
rewrite hS lee_fin in hSmall.
have hs0 : 0 < omega*(d/2)^+m by rewrite mulr_gt0 ?exprn_gt0 ?divr_gt0 ?ltr0n.
have h := @ler_wpM2l R alpha (normr_ge0 _) _ _ hSmall.
have hUpper : alpha*(omega*(d/2)^+m) <= 2*c.
  apply: le_trans h (le_trans hCompare _).
  rewrite mulrC mulr_natr mulr2n.
  exact: lerD hA hB.
have hScaled : alpha <= (2*c)/(omega*(d/2)^+m) by rewrite ler_pdivlMr //; exact: hUpper.
rewrite /c (@giusti_3_8_morrey_power_factor R m p d omega G hp hd hOmega) in hScaled.
exact: hScaled.
Qed.
End SobolevMorreyEstimate.
