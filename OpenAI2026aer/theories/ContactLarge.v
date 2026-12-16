(** OpenAI (2026), Lemma 4.1. Oscillation of the product
    of the scalar periodisations. It suffices to estimate
    the oscillation at integer multiples of the bottom scale. *)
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
  ContactHeat ContactProducts ContactProductHeat ContactSeries ContactTail
  ContactRegular ContactScalar ContactCentre ContactCell ContactPenalty.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Large.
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
Variables a l : R.
Local Notation G := (@aer_contact_scalar R).
Local Notation P := (@aer_contact_product R n c f).
Local Notation coeff := (@aer_contact_product_coefficient R n).
Hypothesis ap : 0 < a.
Hypothesis lp : 0 < l.
Hypothesis per : @aer_contact_periodisation R a l G f.

(** Source for [aer_contact_product_periodic]: blueprint ct:new-conventions.
    A lattice shift changes each coordinate by an integer
    multiple of l. *)
Theorem aer_contact_product_periodic :
    @aer_contact_periodic_kernel R n l P.
Proof.
move=> x s z; rewrite /P /=.
congr (_ * _); apply: eq_bigr=> i _.
rewrite /aer_contact_lattice_vector !ffunE.
exact (@aer_contact_periodic_int R a l f ap per (z i) (x i) s).
Qed.

Local Lemma multiple (L d : R) :
    0 < d -> exists N : nat, (0 < N)%N /\ L <= N%:R*a /\ (N%:R*a)^-1 <= d.
Proof.
move=> dp.
have ip : 0 < d^-1 by rewrite invr_gt0.
have bp : 0 < `|L|+d^-1 by have := normr_ge0 L; lra.
pose N := Num.Def.archi_bound ((`|L|+d^-1)/a).
have b : (`|L|+d^-1)/a < N%:R := archi_boundP (ltW (divr_gt0 bp ap)).
have np := lt_trans (divr_gt0 bp ap) b.
have tp := mulr_gt0 np ap.
rewrite ltr_pdivrMr // in b.
exists N; split; first by rewrite -(@ltr0n R N).
split.
- have := ler_norm L; by lra.
- have h : d^-1 <= N%:R*a by have := normr_ge0 L; lra.
  by rewrite -[leRHS]invrK (@lef_pV2 R _ _ tp ip).
Qed.

Local Lemma bounded (N : nat) :
    (0 < N)%N -> forall x, `|f (x,N%:R*a)| <= f (0,a) + 2*a^-1 + a^-1.
Proof.
move=> np x.
have an : a <= N%:R*a.
  rewrite -[leLHS]mul1r; apply: (ler_wpM2r (ltW ap)).
  by rewrite ler1n.
have tp := lt_le_trans ap an.
have small : (N%:R*a)^-1 <= a^-1 by rewrite (@lef_pV2 R _ _ tp ap).
have osc := @aer_contact_scalar_oscillation R a l f ap lp per x _ an.
have pos := @aer_contact_centre_positive R a l f ap per _ an.
have high := @aer_contact_centre_stretch R a l f ap lp per N np.
have h := ler_normD (f (0,N%:R*a)) (f (x,N%:R*a)-f (0,N%:R*a)).
rewrite [f (0,_) + _]addrC subrK (gtr0_norm pos) in h.
exact (le_trans h (lerD high (le_trans osc small))).
Qed.

(** Source for [aer_contact_product_oscillation]: blueprint ct:new-periodised.
    The estimate for the factors gives an arbitrarily small
    uniform oscillation of the kernel at some scale above L. *)
Theorem aer_contact_product_oscillation : @aer_contact_oscillation R n P.
Proof.
move=> L eps ep.
pose B := f (0,a) + 2*a^-1 + a^-1.
have ip : 0 < a^-1 by rewrite invr_gt0.
have bp : 0 <= B.
  have pos := @aer_contact_centre_positive R a l f ap per a (lexx _).
  rewrite /B; by lra.
pose M := `|c| * coeff B.
have [d [dp de]] := @aer_contact_scale R `|M| eps (normr_ge0 _) ep.
have [N [np [high small]]] := multiple L dp.
pose t := N%:R*a.
have an : a <= t.
  rewrite /t -[leLHS]mul1r; apply: (ler_wpM2r (ltW ap)).
  by rewrite ler1n.
have bound := bounded np.
exists t; split; first exact high.
move=> x.
have diff i : `|f (x i,t) - f ((0 : X) i,t)| <= d.
  rewrite ffunE.
  exact (le_trans (@aer_contact_scalar_oscillation R a l f ap lp per
    (x i) t an) small).
have b := @aer_contact_product_difference R n B d
  (fun i => f (x i,t)) (fun i => f ((0 : X) i,t)) bp (ltW dp)
  (fun i => bound (x i)) (fun i => bound ((0 : X) i)) diff.
rewrite /P /= -mulrBr normrM.
apply: le_lt_trans (ler_wpM2l (normr_ge0 _) b) _.
rewrite mulrA.
exact (le_lt_trans (ler_wpM2r (ltW dp) (ler_norm M)) de).
Qed.
End Large.
