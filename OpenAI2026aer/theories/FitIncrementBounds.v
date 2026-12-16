(** OpenAI (2026), Lemma 7.1. Two simultaneous bounds for the graph increments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional
  FitIteration FitEvaluation FitSmooth FitJetBound GluedJet GluedJetSum
  FitConjugate FitStar FitRealPart FitValueSum FitVector FitHistory FitAccumulation
  DescentScale FitFamily FitInitialJet.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor NormDifferentialFiniteCalculus NormClassHigherFields.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric HilbertFormCompactness.
From Federer Require Import GrassmannAbbreviations NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitIncrementBounds.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation phase := (@aer_fit_phase R).
Local Notation freq k h := (\sum_(i<m) nu k i*(h : E) i).
Local Notation dir := (@aer_fit_direction R m).
Local Notation re := (@ComplexScalars.re R).
Local Notation law := (ComplexScalars.laws R).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation D := (@aer_fit_directional R m).
Variable l : nat.
Local Notation Y := (R_n R l).
Local Notation NY := (inner_norm (@euclidean_inner_productP R l)).
Local Notation gy := (inner_norm_real_norm (@euclidean_inner_productP R l)).
Local Notation field := ('I_l -> coeff).
Local Notation S := (@aer_fit_system R m 'I_l).
Local Notation diff a b := (fun j k => a j k-b j k).
Local Notation basis := (@coordinate_basis R m).
Local Notation e := (@coordinate_basis R l).
Local Notation term a i := (@aer_fit_real_field R m Y (e i) (a i)).
Local Notation jet := (@aer_glued_jet R E Y NO NY gE gy).

Local Notation vec := (fun a z => (@aer_fit_vector R m l a z : Y)).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation Re := (@aer_fit_real_part R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation real := (fun a : field => forall i, star (a i) = a i).
Local Notation plus a b := (fun i k => a i k+b i k).
Variables (T : int) (p : R).
Local Notation ctl := (@aer_fit_scale_control R m l T p).
Variables K B M : R.
Local Notation rate n := (M/(2^+n)).

Variables (s D : R) (k j : nat).
Local Notation r := (aer_scale_radius 2 s).
Local Notation b n := (M*(r n/s)^+j).
Local Notation budget := (@aer_fit_accumulated R K B M).
Local Notation cost := (@aer_fit_accumulated R (D* l%:R*s) B M).
Local Notation repr n x f := (ctl x (D*r n) f (budget n)).
Local Notation jets n f := (jet setT f k s (cost n)).


(** Source for [aer_fit_increment_bounds]: blueprint ce:fit.
    Carry the physical derivatives and the Fourier bounds in
    the current and all smaller units. *)
Definition aer_fit_increment_bounds n x f := repr n x f /\ jets n f.
Local Notation ok := aer_fit_increment_bounds.

(** Source for [aer_fit_increment_zero]: blueprint ce:fit.
    Both bounds are zero for the horizontal plane. *)
Lemma aer_fit_increment_zero x : ok 0%N x (fun _ => 0).
Proof.
split; first exact (@aer_fit_accumulated_initial R m l T p K B M x _).
rewrite /cost /aer_fit_accumulated expr0 divr1 subrr !mulr0.
exact (@aer_glued_jet_zero R E Y NO NY gE gy setT k s
  (fun x _ => norm_full_domain_interior NO x)).
Qed.

Hypotheses (tp : 0 <= T) (high : k.+2%:Z <= T)
  (jk : (k <= j)%N) (jp : (0 < j)%N)
  (sp : 0 < s) (dp : 1 <= D) (bp : 0 <= B)
  (kp : 0 <= K) (mp : 0 <= M).

(** Source for [aer_fit_increment_bound]: blueprint ce:fit.
    Dropping the higher powers of the radius leaves a
    geometric series. *)
Lemma aer_fit_increment_bound n : b n <= rate n.
Proof.
have /andP[rp low] := @aer_fit_radius R s sp n.
have ratio : 0 <= r n/s <= 1.
  by rewrite (divr_ge0 (ltW rp) (ltW sp)) ler_pdivrMr // mul1r.
have drop := @aer_fit_power_drop R (r n/s) 1 j ratio jp.
have eqn : r n/s = (2^+n)^-1 by rewrite /r /aer_scale_radius mulrAC divff ?gt_eqF // mul1r.
rewrite expr1 [in leRHS]eqn in drop.
exact (ler_wpM2l mp drop).
Qed.

(** Source for [aer_fit_increment_advance]: blueprint ce:fit.
    Add one graph correction on the current scale. Its
    estimates on the full base are independent of the number
    of preceding fits. *)
Theorem aer_fit_increment_advance n x f a :
  @aer_fit_scale_supply R m T p K ->
  ok n x f -> S T a (B*b n) ->
  ok n.+1 x (fun y => f y+D*r n *: vec a ((D*r n)^-1 *: (y-x))).
Proof.
move=> supply [rep jets0] ac.
have lp := ler0n R l.
have dp0 := le_trans ler01 dp.
have rp := (andP (@aer_fit_radius R s sp n)).1.
have pos := mulr_gt0 (lt_le_trans ltr01 dp) rp.
have next := ler_wpM2l dp0 (@aer_fit_radius_order R s sp n.+1 n (leqnSn n)).
have bound := ler_wpM2l bp (aer_fit_increment_bound n).
split.
- exact (@aer_fit_accumulated_advance R m l T p K B M tp n x _ _ f a _
    supply pos next rep ac bound).
have cap : S k.+2%:Z a (B*b n)
  by move=> i; exact (aer_fit_wiener_order high (le_refl _) (ac i)).
have delta := @aer_fit_initial_jet R E Y NO NY gE gy setT (vec a) k s D B l%:R M j
  sp dp bp lp mp jk n x (@aer_fit_vector_jet R m l k _ _ cap)
  (fun y _ => norm_full_domain_interior NO y).
rewrite aer_fit_accumulated_step.
have eqn : D* l%:R*s*(B*rate n) = D* l%:R*B*s*rate n by ring.
rewrite eqn; exact (aer_glued_jet_add jets0 delta).
Qed.

(** Source for [aer_fit_increment_totals]: blueprint ce:fit.
    In both the initial and the current units the constants
    remain bounded by fixed multiples of the initial height. *)
Theorem aer_fit_increment_totals n x f :
  ok n x f ->
  ctl x (D*r n) f (2*K*B*M) /\ jet setT f k s (2*(D* l%:R*s)*B*M).
Proof.
move=> [rep jets0].
have total := @aer_fit_accumulated_bound R K B M kp bp mp n.
have pos : 0 <= D* l%:R*s := mulr_ge0 (mulr_ge0 (le_trans ler01 dp) (ler0n _ _)) (ltW sp).
have pay := @aer_fit_accumulated_bound R (D* l%:R*s) B M pos bp mp n.
split.
- move=> t pos0 low; have [a [ac ar av]] := rep t pos0 low.
  exists a; split=> // i; exact (aer_fit_wiener_order (le_refl _) total (ac i)).
have room : 0 < s <= s by rewrite sp lexx.
have size : 0 <= cost n.
  have le : rate n <= M by rewrite ler_pdivrMr ?exprn_gt0 //; exact (ler_peMr mp (ler_weXn2l (ler1n R 2) (leq0n n))).
  have diff0 : 0 <= M-rate n by rewrite subr_ge0.
  exact (mulr_ge0 (mulr_ge0 pos bp) (mulr_ge0 (ler0n _ _) diff0)).
exact (aer_glued_jet_monotone jets0 room size pay).
Qed.
End FitIncrementBounds.
