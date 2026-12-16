(** OpenAI (2026), Lemma 7.1. Translation by one cell of the grid *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPhase FitSumExistence FitSum FitSynthesis
  FitTensor FitProductLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery.

Section FitCycle.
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

Local Notation mass n := ((n%:R:C)^+m).
Local Notation vol n := ((n%:R:R)^+m).
Local Notation basis := (@coordinate_basis R m).
Local Notation step n := (len/n%:R).


(** Source for [aer_fit_next_inside]: blueprint eq:ce:inverse.
    Return to zero at the last grid point. *)
Lemma aer_fit_next_inside n (j : 'I_n) :
  ((if j.+1 < n then j.+1 else 0) < n)%N.
Proof.
case: (ltnP j.+1 n)=> // _; exact (leq_ltn_trans (leq0n _) (ltn_ord j)).
Qed.

(** Source for [aer_fit_next]: blueprint eq:ce:inverse.
    This is cyclic incrementation on one coordinate. *)
Definition aer_fit_next n (j : 'I_n) : 'I_n :=
  Ordinal (aer_fit_next_inside j).
Local Notation next := aer_fit_next.

(** Source for [aer_fit_next_injective]: blueprint eq:ce:inverse.
    At most one index can return to zero. *)
Lemma aer_fit_next_injective n : injective (@next n).
Proof.
move=> i j hit.
have same := congr1 (fun z : 'I_n => (z : nat)) hit.
apply/val_inj=> /=.
rewrite /next /= in same.
case: (ltnP i.+1 n)=> in0 in same *; case: (ltnP j.+1 n)=> jn // in same *.
- by case: same.
have hi : i.+1 = n by apply/eqP; rewrite eqn_leq in0 (ltn_ord i).
have hj : j.+1 = n by apply/eqP; rewrite eqn_leq jn (ltn_ord j).
by case: (etrans hi (esym hj)).
Qed.

(** Source for [aer_fit_cycle]: blueprint eq:ce:inverse.
    Translate all sample indices by one unit in direction [i]. *)
Definition aer_fit_cycle n (i : 'I_m) (x : F0 n) : F0 n :=
  [ffun j => if j == i then next (x j) else x j].
Local Notation cycle := aer_fit_cycle.

(** Source for [aer_fit_cycle_bijective]: blueprint eq:ce:inverse.
    The translation permutes the finite grid. *)
Lemma aer_fit_cycle_bijective n i : bijective (@cycle n i).
Proof.
apply: injF_bij=> x y same; apply/ffunP=> j.
have := congr1 (fun z : F0 n => z j) same; rewrite /cycle !ffunE.
case: (j == i)=> //; exact: aer_fit_next_injective.
Qed.

(** Source for [aer_fit_cycle_node]: blueprint eq:ce:inverse.
    Away from the last cell, displacement by the mesh size
    gives exactly the next midpoint. *)
Lemma aer_fit_cycle_node n (i : 'I_m) (x : F0 n) :
  ((x i).+1 < n)%N ->
  node (cycle i x) = node x + step n *: basis i.
Proof.
move=> lt; apply/ffunP=> j.
rewrite /node /cycle /basis !ffunE.
case: (eqVneq j i)=> [->|ne]; last by rewrite scaler0 addr0.
change (sample (next (x i)) = sample (x i)+step n*1).
rewrite /next /sample /= lt mulr1 -addn1 natrD; by ring.
Qed.

(** Source for [aer_fit_cycle_wrap]: blueprint eq:ce:inverse.
    The last midpoint is close to the right endpoint and
    its successor is equally close to the left endpoint. *)
Lemma aer_fit_cycle_wrap n (i : 'I_m) (x : F0 n) :
  (n <= (x i).+1)%N ->
  node (cycle i x) i = -pi+pi/n%:R /\
  node x i+step n = pi+pi/n%:R.
Proof.
move=> le.
have eqn : (x i).+1 = n by apply/eqP; rewrite eqn_leq le (ltn_ord _).
have np : 0 < (n%:R:R) by rewrite ltr0n; exact (leq_ltn_trans (leq0n _) (ltn_ord (x i))).
have one : (x i)%:R+1 = n%:R :> R by rewrite natr1 eqn.
split.
- by rewrite /node /cycle !ffunE eqxx /next /sample /= eqn ltnn mul0r addr0.
rewrite /node ffunE /sample.
apply: (mulIf (lt0r_neq0 np)).
rewrite !mulrDl !(divfK (lt0r_neq0 np)).
rewrite -one; by ring.
Qed.
End FitCycle.
