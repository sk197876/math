(** OpenAI (2026), Lemma 7.1. The measured difference in the second coordinates *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitPhase FitAction RealIntegrals FitCurve FitMeasure.
From Federer Require Import ComplexScalarCoordinateBounds MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws.
From Federer Require Import GrassmannAbbreviations RealMetricBackground CompactCarriedContinuousIntegral RadonMeasureUP.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm EuclideanCoordinateTopology
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness.
From OpenAI2026aer Require Import BundleCut FitContinuousAction FitIntegratedSeries FitSmooth
  FitEvaluation FitScalarMode.
From OpenAI2026aer Require Import FitDyadicAction FitIntegratedArithmetic FitIntegratedMeasure FitIntegratedExtension FitMomentTransfer.
From Federer Require Import MeasureRestriction.
From OpenAI2026aer Require Import FitMomentPatch FitMomentComparison.
From OpenAI2026aer Require Import FitMomentPair FitPairPatch FitMomentGeometry FitMomentWindow FitCellScale
  FitPairHeight FitCutoffs FitConcentric FitRingSquare FitIteration FitVector FitConjugate.
From Federer Require Import Hom CircularTrigonometryUP CircularTrigonometrySealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPairMoments.
Variables (R : realType) (X : metricType R).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).


Local Notation line := (real_line_metric R).
Local Notation rc f := (continuous (f : X -> line)).
Variable m : nat.
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space ip).
Local Notation W := (@aer_fit_wiener R m).
Local Notation Q := ((m+2)%:Z).
Local Notation V := (@aer_fit_function R m).
Local Notation P := (@aer_fit_character R m).
Local Notation ct := (@aer_fit_complex_field R X).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation test := (@aer_fit_scalar_test R m).
Local Notation ii := (ComplexScalars.ii R).

Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation integrated := (@aer_fit_integrated R m X action).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation pair := (@aer_fit_pair_coordinates R m X).

Variable l : nat.
Local Notation E := (R_n R m).
Local Notation Z := (R_n R l).
Local Notation norm := (inner_norm ip).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation patch := (@aer_fit_moment_patch R X m mu l).
Variables (base : X -> E) (vertical : X -> Z) (core : set X) (D : R)
  (c : Y -> R) (cuts : nat -> coeff) (b : coeff) (B : R) (n : nat).
Local Notation unit r := (D*r).
Local Notation scale r := (((unit r)^+m)^-1).
Local Notation h x r := (fun u : X => ((unit r)^-1 *: (base u-x) : Y)).
Local Notation v f r := (fun u : X => ((unit r)^-1 *: (vertical u-f (base u)) : Z)).
Local Notation piece x r := [set u : X | core u /\ norm (base u-x) <= 120*r].

Local Notation z := (cuts 88%N).
Local Notation local0 := (@aer_fit_pair_patch R X m mu l base vertical core D c z).
Local Notation rho := (D^-1).
Local Notation rad i := ((i : nat)%:R*rho).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation vec := (@aer_fit_vector R m l).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation field := ('I_l -> coeff).
Local Notation real := (fun a : field => forall i, star (a i) = a i).
Local Notation S := (@aer_fit_system R m 'I_l).
Local Notation diff a b := (fun j k => a j k-b j k).
Local Notation sub a b := (fun k => a k-b k).
Variables (chi : E -> R) (dc : E -> Hom E R^o) (K : R).
Variables (x y : E) (r t d : R).
Hypotheses (tp : 0 < t) (lo : t <= r) (hi : r <= 2*t) (near : norm (x-y) <= r)
  (dp : 0 < D) (ratio : r = d*t) (cases : d = 1 \/ d = 2)
  (room : 4*(rad 128%N) < pi)
  (family : @aer_fit_cutoffs R m n rho cuts b B)
  (wt : @aer_fit_ring_test R m rho chi c dc K).
Variables (f g : E -> Z) (a e : field) (w : Z) (alpha U A H L0 L M0 M : R).
Local Notation lambda := (d^+m.+1).
Local Notation price := (B*(lambda*M0+M)).
Hypotheses (order : Q <= n%:Z)
  (ac : S Q a alpha) (ec : S Q e alpha) (ar : real a) (er : real e)
  (rep1 : forall z0, norm z0 <= rad 80%N -> f (y+(D*t) *: z0) = w+(D*t) *: (vec a z0 : Z))
  (rep2 : forall z0, norm z0 <= rad 80%N -> g (y+(D*t) *: z0) = w+(D*t) *: (vec e z0 : Z))
  (left : local0 U A H L0 M0 x r f) (right : local0 U A H L M y t g).


(** Source for [aer_fit_pair_moments]: blueprint eq:ce:overlap.
    The two projected first moments have the same test
    on a smaller ball. Subtraction bounds the product of
    the fitted difference with the measured mass. *)
Theorem aer_fit_pair_moments :
  exists u a0 e0, [ /\ W (-Q) u U, W Q a0 A, W Q e0 H, mul z (mul a0 e0) = z &
    W (-Q) (mul z (sub u a0)) L /\
    forall i, (i < 60)%N -> forall j, W (-Q) (mul (cuts i) (mul (diff e a j) u)) price ].
Proof.
have pos : 0 < d by case: cases=> -> //.
have [first second] := @aer_fit_pair_units R m r t D d ratio cases.
have relation := @aer_fit_pair_change R m x y r t D d ratio cases X base.
have lp : 0 <= lambda by rewrite exprn_ge0 ?ltW.
have [u [a0 [e0 [uc bc hc inv [low test]]]]] :=
  @aer_fit_moment_pair R X m mu hm l (h x r) (h y t) (piece x r) (piece y t)
    (scale r) (scale t) c z (v f r) (v g t) d lambda lp second U A H L0 L M0 M _
    left.2 right.2 relation right.1.
exists u,a0,e0; split=> //; split=> // i i60 j.
have ck := @aer_fit_cutoff_band R m n rho cuts b B family i (leq_trans i60 (isT : (60 <= 128)%N)).
have rc := aer_fit_wiener_order order (le_refl _) (aer_fit_band_bound ck).
apply: (test _ _ j _ _ rc (aer_fit_wiener_subtract (ec j) (ac j))).
move=> z0 [hit ne].
have [common one] : core z0 /\ (norm (base z0-x) <= 120*r \/ norm (base z0-y) <= 120*t).
  case: hit=> [[bz inside]|[bz inside]].
  - exact (conj bz (or_introl inside)).
  exact (conj bz (or_intror inside)).
have [cx cy zx zy [cz small]] := @aer_fit_pair_plateau R m x y r t D n tp lo hi
  near dp room cuts b B family chi c dc K wt i (base z0) i60 one ne.
split.
- split.
  + exact (conj common cx).
  + exact (conj common cy).
  + exact zx.
  + exact zy.
  + exact cz.
have rp : 0 < rho by rewrite invr_gt0.
have le : 60*rho <= rad 80%N by rewrite ler_pM2r // ler_nat.
have qp : 0 <= Q by [].
exact (@aer_fit_pair_height R m l Q qp a e alpha alpha f g y w (D*r) (D*t)
  d (rad 80%N) (mulr_gt0 dp tp) first ac ec ar er rep1 rep2 (base z0) (vertical z0) j
  (le_trans (ltW small) le)).
Qed.
End FitPairMoments.
