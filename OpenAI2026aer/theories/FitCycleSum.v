(** OpenAI (2026), Lemma 7.1. Summation by parts on the period cube *)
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitCycle.

Section FitCycleSum.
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
Local Notation basis := (@coordinate_basis R m).
Local Notation step n := (len/n%:R).
Local Notation cycle := (@aer_fit_cycle m).
Local Notation shifted n i x := (x+step n *: basis i).
Local Notation moment f k := (fun x => f x*phase (-k) x).


(** Source for [aer_fit_coordinate_phase]: blueprint eq:ce:inverse.
    Translation along a coordinate axis acts on a character
    through its corresponding frequency. *)
Lemma aer_fit_coordinate_phase (i : 'I_m) k x h :
  phase (-k) x = P (nu k i*h)*phase (-k) (x+h *: basis i).
Proof.
have axis : P (nu k i*h) = phase k (h *: basis i).
  rewrite /phase (bigD1 i) //= /basis !ffunE eqxx big1 ?addr0 //.
  - change (P (nu k i*h) = P (nu k i*(h*1))); by rewrite mulr1.
  by move=> j ne; rewrite !ffunE (negbTE ne) scaler0 mulr0.
have nil : phase 0 (h *: basis i) = 1.
  rewrite /phase big1 ?aer_fit_phase_zero //.
  by move=> j _; rewrite ffunE mul0r.
by rewrite axis aer_fit_character_translation [phase _ _*(_*_)]mulrCA
  -aer_fit_character_frequency subrr nil mulr1.
Qed.

(** Source for [aer_fit_mesh_translate]: blueprint eq:ce:inverse.
    The values at a wrapped index may be set to zero when
    the support stays away from the boundary. *)
Lemma aer_fit_mesh_translate n i k f :
  (0 < n)%N -> pi/n%:R <= pi/2 ->
  (forall x, pi/2 <= `|(x : E) i| -> f x = (0:C)) ->
  avg n (fun x => f (shifted n i x)*phase (-k) x) =
    P (nu k i*step n)*avg n (moment f k).
Proof.
move=> np close off.
rewrite /avg mulrA mulr_sumr.
rewrite [in RHS](reindex _ (onW_bij _ (@aer_fit_cycle_bijective m n i))).
congr (_ / _); apply: eq_bigr=> z _.
case: (ltnP (z i).+1 n)=> [inside|edge].
- by rewrite (@aer_fit_cycle_node R m n i z inside) (aer_fit_coordinate_phase i k _ (step n)); ring.
have [first last] := @aer_fit_cycle_wrap R m n i z edge.
have pos : 0 < pi/n%:R by rewrite divr_gt0 ?ltr0n //; exact: pp.
have lo : pi/2 <= `|node (cycle i z) i|.
  rewrite first; have cap := ler_norm (-(-pi+pi/n%:R)); rewrite normrN in cap.
  apply: le_trans _ cap; by lra.
have hi : pi/2 <= `|(shifted n i (node z)) i|.
  have single : (step n *: basis i) i = step n.
    rewrite /basis !ffunE eqxx.
    change (step n*1 = step n); by rewrite mulr1.
  rewrite ffunE single.
  apply: le_trans _ (ler_norm _); by lra.
by rewrite (off _ lo) (off _ hi) !mul0r mulr0.
Qed.

(** Source for [aer_fit_mesh_increment]: blueprint eq:ce:inverse.
    The forward difference acquires the increment of the
    positive phase on transferring it to the negative character. *)
Lemma aer_fit_mesh_increment n i k f :
  (0 < n)%N -> pi/n%:R <= pi/2 ->
  (forall x, pi/2 <= `|(x : E) i| -> f x = (0:C)) ->
  avg n (fun x => (f (shifted n i x)-f x)*phase (-k) x) =
    (P (nu k i*step n)-1)*avg n (moment f k).
Proof.
move=> np close off.
have eqn : (fun x => (f (shifted n i x)-f x)*phase (-k) x) =
    (fun x => f (shifted n i x)*phase (-k) x-f x*phase (-k) x)
  by apply: funext=> x; rewrite mulrBl.
by rewrite eqn aer_fit_mesh_shift (aer_fit_mesh_translate k np close off) mulrBl mul1r.
Qed.
End FitCycleSum.
