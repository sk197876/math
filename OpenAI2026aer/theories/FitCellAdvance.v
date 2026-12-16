(** OpenAI (2026), Lemma 7.1. Simultaneous control at the present and smaller radii *)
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
From OpenAI2026aer Require Import FitIncrementBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitCellAdvance.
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

Local Notation ok := (@aer_fit_increment_bounds R m l T p K B M s D k).
Local Notation slope := (2*D* l%:R*B).
Local Notation window := (2*K*B).
Local Notation update x n f a := (fun z => f z+D*r n *: vec a ((D*r n)^-1 *: (z-x))).
Hypotheses (tp : 0 <= T) (high : k.+2%:Z <= T)
  (jk : (k <= j)%N) (jp : (0 < j)%N)
  (sp : 0 < s) (dp : 1 <= D) (bp : 0 <= B)
  (kp : 0 <= K) (mp : 0 <= M).


(** Source for [aer_fit_cell_prior]: blueprint ce:fit.
    Before the step the physical jet and all smaller
    periodic representatives have uniform bounds. *)
Theorem aer_fit_cell_prior n x f :
  ok n x f -> ctl x (D*r n) f (window*M) /\ jet setT f k s (slope*M*s).
Proof.
move=> prior.
have [first second] := @aer_fit_increment_totals R m l T p K B M s D k sp dp bp kp mp
  n x f prior.
have eqn : 2*(D* l%:R*s)*B*M = slope*M*s by ring.
by rewrite eqn in second; split.
Qed.

(** Source for [aer_fit_cell_advance]: blueprint ce:fit and eq:ce:overlap.
    The representative on the present ball is retained
    after the update, in addition to the data needed
    for the next induction step. *)
Theorem aer_fit_cell_advance n x f a :
  @aer_fit_scale_supply R m T p K ->
  ok n x f -> S T a (B*b n) ->
  [ /\ ok n.+1 x (update x n f a),
    ctl x (D*r n) (update x n f a) (window*M) &
    jet setT (update x n f a) k s (slope*M*s) ].
Proof.
move=> supply prior ac.
have next := @aer_fit_increment_advance R m l T p K B M s D k j tp high jk jp
  sp dp bp mp n x f a supply prior ac.
have rp := (andP (@aer_fit_radius R s sp n)).1.
have pos := mulr_gt0 (lt_le_trans ltr01 dp) rp.
have le := ler_wpM2l bp (@aer_fit_increment_bound R M s j jp sp mp n).
have old := @aer_fit_accumulated_advance R m l T p K B M tp n x _ _ f a _
  supply pos (le_refl _) prior.1 ac le.
have paid := @aer_fit_accumulated_bound R K B M kp bp mp n.+1.
split=> //; last exact (@aer_fit_cell_prior n.+1 x _ next).2.
move=> u up low; have [g [gc gr val]] := old u up low.
exists g; split=> // i; exact (aer_fit_wiener_order (le_refl _) paid (gc i)).
Qed.
End FitCellAdvance.
