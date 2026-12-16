(** OpenAI (2026), Lemma 7.1. Repeated integration by parts on the period cube *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitCycle FitCycleSum FitPhaseRemainder FitAverage FitAverageAction FitCycleDerivative FitAverageDerivative FitAverageMode FitLaplacian FitPeak.

Section FitAveragePowers.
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
Local Notation frequency i k := (ii*emb (nu k i)).
Local Notation scale n := (emb (step n)).
Local Notation limit := (@aer_fit_average R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation Q := ((m+2)%:Z).


(** Source for [aer_fit_differentiated_modes]: blueprint eq:ce:inverse.
    A pure differential of order [r] multiplies the coefficient
    by the corresponding power of the frequency. *)
Theorem aer_fit_differentiated_modes (u : nat -> E -> C) i d A k a :
  0 <= A ->
  (forall r, (r <= d)%N -> forall x, N (u r x) <= A) ->
  (forall r, (r <= d)%N -> forall x y, N (u r x-u r y) <= A*NO (x-y)) ->
  (forall r, (r < d)%N -> forall x : E, pi/2 <= `|x i| -> u r x = 0) ->
  (forall r, (r < d)%N -> forall x h, cube x -> 0 < h -> h <= 1 ->
    N (u r (x+h *: basis i)-u r x-emb h*u r.+1 x) <= A*h^+2) ->
  limit (moment (u 0%N) k) a -> `|nu k i|^+d*N a <= A.
Proof.
move=> ap sup lip off rem act.
have step r (rd : (r <= d)%N) :
    limit (moment (u r) k) ((frequency i k)^+r*a).
  elim: r rd=> [|r ih] rd; first by rewrite expr0 mul1r.
  have low := ltnW rd.
  have [b good] := @aer_fit_mode_exists R m (u r.+1) k A ap (sup _ rd) (lip _ rd).
  have eqn := @aer_fit_average_derivative R m i k (u r) (u r.+1)
    _ b A A ap ap (fun x _ => sup _ low x) (off r rd) (rem _ rd) (ih low) good.
  by rewrite exprS -mulrA -eqn.
have bound := step d (leqnn _).
have le : N ((frequency i k)^+d*a) <= A.
  apply: (aer_fit_average_bound bound ap)=> x _.
  by rewrite complex_modulus_mul aer_fit_character_modulus mulr1; exact (sup _ (leqnn _) x).
have abs0 r : N ((frequency i k)^+r) = `|nu k i|^+r.
  elim: r=> [|r ih].
  - rewrite !expr0; by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1.
  by rewrite !exprS complex_modulus_mul ih complex_modulus_mul
    aer_fit_imaginary_modulus complex_modulus_real mul1r.
by rewrite complex_modulus_mul abs0 in le.
Qed.

(** Source for [aer_fit_test_coefficients]: blueprint eq:ce:inverse.
    The coordinate estimates give a single weighted series
    of Fourier coefficients for the test. *)
Theorem aer_fit_test_coefficients f (u : 'I_m -> nat -> E -> C) d A :
  0 <= A -> (forall x, N (f x) <= A) ->
  (forall x y, N (f x-f y) <= A*NO (x-y)) ->
  (forall i, u i 0%N = f) ->
  (forall i r, (r <= d)%N -> forall x, N (u i r x) <= A) ->
  (forall i r, (r <= d)%N -> forall x y, N (u i r x-u i r y) <= A*NO (x-y)) ->
  (forall i r, (r < d)%N -> forall x : E, pi/2 <= `|x i| -> u i r x = 0) ->
  (forall i r, (r < d)%N -> forall x h, cube x -> 0 < h -> h <= 1 ->
    N (u i r (x+h *: basis i)-u i r x-emb h*u i r.+1 x) <= A*h^+2) ->
  exists a, W (-Q+d%:Z) a ((2^+m*2)*((m%:R+1)^+d*A)) /\
    forall k, limit (moment f k) (a k).
Proof.
move=> ap sup bound zero caps lips off rem.
have [a all] := choice (fun k => @aer_fit_mode_exists R m f k A ap sup bound).
exists a; split=> //.
apply: aer_fit_decay_bound=> //.
- move=> k; apply: (aer_fit_average_bound (all k) ap)=> x _.
  by rewrite complex_modulus_mul aer_fit_character_modulus mulr1; exact (sup x).
move=> k i.
apply: (@aer_fit_differentiated_modes (u i) i d A k (a k) ap (caps i) (lips i)
  (off i) (rem i)).
by rewrite zero.
Qed.
End FitAveragePowers.
