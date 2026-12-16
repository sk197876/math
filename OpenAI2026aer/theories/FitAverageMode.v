(** OpenAI (2026), Lemma 7.1. Existence of the Fourier coefficients of a Lipschitz function *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric FiniteCoordinates RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPhase FitSumExistence FitSum FitSynthesis
  FitTensor FitProductLimit.
From Federer Require Import UniformEllipticCoefficients.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitAverage FitAction FitAverageAction FitPhaseRemainder FitIncrement.

Section FitAverageMode.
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

Local Notation G := (@aer_fit_grid m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation W1 := (@aer_fit_circle_weight R).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_phase R).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation circle a := (@aer_fit_synthesis R _ R a mode).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation phase := (@aer_fit_character R m).
Local Notation sample := (@aer_fit_sample R).
Local Notation F0 n := {ffun 'I_m -> 'I_n}.

Local Notation len := (pi+pi).
Local Notation node := (@aer_fit_node R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation pp := (real_trigonometry_pi_positive basic).

Local Notation refine := (@aer_fit_refine m).
Local Notation mass n := ((n%:R:C)^+m).
Local Notation vol n := ((n%:R:R)^+m).
Local Notation avg := (@aer_fit_mesh R m).
Local Notation limit := (@aer_fit_average R m).
Local Notation V := (@aer_fit_function R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation basis := (@coordinate_basis R m).
Local Notation moment f k := (fun x => f x*phase (-k) x).


(** Source for [aer_fit_coordinate_step]: blueprint eq:ce:inverse.
    A uniform bound on the coordinate differences gives
    any prescribed bound in the Euclidean norm. *)
Lemma aer_fit_coordinate_step e : 0 < e ->
  exists d, 0 < d /\ forall x y : E, (forall i, `|x i-y i| <= d) ->
    NO (x-y) <= e.
Proof.
move=> ep.
have step : 0 < (m%:R+1:R) by rewrite addrC ltr_wpDr ?ltr01 ?ler0n.
pose d := e/(m%:R+1).
have dp : 0 < d := divr_gt0 ep step.
exists d; split=> // x y close.
have le : (\sum_(i<m) `|(x-y) i|) <= \sum_(i<m) d.
  by apply: ler_sum=> i _; rewrite !ffunE; exact: close.
rewrite sumr_const card_ord -[d *+ m]mulr_natr in le.
apply: le_trans (@euclidean_norm_coordinate_sum R m (x-y)) _.
apply: le_trans le _.
rewrite -[e in _ <= e](divfK (lt0r_neq0 step)).
by rewrite -/d ler_pM2l // lerDl.
Qed.

(** Source for [aer_fit_mode_distance]: blueprint eq:ce:inverse.
    A character has Lipschitz constant bounded by twice
    the frequency weight. *)
Lemma aer_fit_mode_distance k x y :
  N (phase k x-phase k y) <= (2*F k)*NO (x-y).
Proof.
apply: le_trans (@aer_fit_phase_difference_bound R _ _) _.
rewrite -sumrB -mulrA.
have eqn : (\sum_(i<m) (nu k i*x i-nu k i*y i)) =
    \sum_(i<m) nu k i*(x-y) i.
  by apply: eq_bigr=> i _; rewrite !ffunE mulrBr.
rewrite eqn; exact (ler_wpM2l (ler0n _ _) (@aer_fit_frequency_linear R m k (x-y))).
Qed.

(** Source for [aer_fit_mode_continuity]: blueprint eq:ce:inverse.
    The oscillation of a weighted character is the sum of
    the contributions from the function and the character. *)
Lemma aer_fit_mode_continuity f k x y A :
  N (f x-f y) <= A*NO (x-y) -> N (f y) <= A ->
  N (f x*phase k x-f y*phase k y) <= (A+A*(2*F k))*NO (x-y).
Proof.
move=> le sup.
have eqn : f x*phase k x-f y*phase k y =
    (f x-f y)*phase k x+f y*(phase k x-phase k y) by ring.
rewrite eqn; apply: le_trans (real_seminorm_triangle gn.1 _ _) _.
rewrite !complex_modulus_mul aer_fit_character_modulus mulr1 mulrDl -[A*_ *NO _]mulrA.
exact (lerD le (ler_pM (complex_modulus_ge0 _) (complex_modulus_ge0 _)
  sup (aer_fit_mode_distance k x y))).
Qed.

(** Source for [aer_fit_mode_exists]: blueprint eq:ce:inverse.
    Compute each Fourier coefficient by averaging on
    the open cube. *)
Theorem aer_fit_mode_exists f k A :
  0 <= A -> (forall x, N (f x) <= A) ->
  (forall x y, N (f x-f y) <= A*NO (x-y)) ->
  exists a, limit (moment f k) a.
Proof.
move=> ap sup bound; apply: aer_fit_average_exists=> e ep.
pose M := A+A*(2*F (-k)).
have mp : 0 <= M by rewrite /M addr_ge0 // !mulr_ge0 ?ap ?ler0n
    ?(ltW (@aer_fit_frequency_positive R m _)).
have sp : 0 < M+1 by lra.
have [d [dp near]] := aer_fit_coordinate_step (divr_gt0 ep sp).
exists d; split=> // x y cx cy le.
apply: le_trans (aer_fit_mode_continuity (-k) (bound x y) (sup y)) _.
apply: le_trans (ler_wpM2l mp (near _ _ le)) _.
rewrite -[e in _ <= e](divfK (lt0r_neq0 sp)) mulrC.
by rewrite ler_pM2l ?lerDl ?divr_gt0.
Qed.
End FitAverageMode.
