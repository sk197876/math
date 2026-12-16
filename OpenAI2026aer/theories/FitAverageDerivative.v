(** OpenAI (2026), Lemma 7.1. Integration by parts in one coordinate *)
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
From OpenAI2026aer Require Import FitAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitCycle FitCycleSum FitPhaseRemainder FitAverage FitAverageAction FitCycleDerivative.

Section FitAverageDerivative.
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


(** Source for [aer_fit_average_comparison]: blueprint eq:ce:inverse.
    If the difference of the means tends to zero, the limits
    of the two sequences coincide. *)
Lemma aer_fit_average_comparison f g a b :
  limit f a -> limit g b ->
  (forall e, 0 < e -> exists n, forall p, (n <= p)%N ->
    N (avg p f-avg p g) < e) ->
  a = b.
Proof.
move=> fa gb small.
have lim := aer_fit_action_subtract (@aer_fit_average_linear R m) fa gb.
have nil : limit (fun y => f y-g y) 0.
  move=> e ep; have [n near] := small _ ep.
  exists n=> p np; by rewrite aer_fit_mesh_shift subr0; exact (near p np).
by apply/eqP; rewrite -subr_eq0; apply/eqP; exact (aer_fit_average_unique lim nil).
Qed.

(** Source for [aer_fit_average_derivative]: blueprint eq:ce:inverse.
    A quadratic bound for the Taylor remainder and compact support
    away from the boundary suffice for the differentiation formula. *)
Theorem aer_fit_average_derivative i k f g a b A B :
  0 <= A -> 0 <= B ->
  (forall x, cube x -> N (f x) <= A) ->
  (forall x, pi/2 <= `|(x : E) i| -> f x = (0:C)) ->
  (forall x h, cube x -> 0 < h -> h <= 1 ->
    N (f (x+h *: basis i)-f x-emb h*g x) <= B*h^+2) ->
  limit (moment f k) a -> limit (moment g k) b ->
  b = frequency i k*a.
Proof.
move=> ap bp bound off rem fa gb.
have [_ _ scale0] := (@aer_fit_average_linear R m).
apply: (aer_fit_average_comparison gb (scale0 (frequency i k) _ _ fa))=> e ep.
pose M := 4* `|nu k i|^+2*A+B.
have mp : 0 <= M by rewrite /M addr_ge0 // !mulr_ge0 ?sqr_ge0 ?ler0n.
have kp : 0 < M+1 by lra.
pose d := Num.min (pi/2) (Num.min (1/2) (e/(M+1)/2)).
have dp : 0 < d by rewrite /d !lt_min !divr_gt0 // ?pp.
have [n [np close]] := aer_fit_mesh_small dp.
exists n=> p le.
have pp0 := leq_trans np le.
have clos := close p le; rewrite /d !le_min in clos.
move/andP: clos=> [left /andP[mid right]].
have lo : 0 < step p by rewrite divr_gt0 ?ltr0n //; exact (addr_gt0 pp pp).
have hi : step p <= 1 by rewrite mulrDl; lra.
rewrite aer_fit_mesh_scale.
apply: le_lt_trans (aer_fit_mesh_derivative k pp0 left off
  (fun x cx => rem x _ cx lo hi) bound) _.
change (M*step p < e).
have sm : step p <= e/(M+1) by rewrite mulrDl; lra.
rewrite ler_pdivlMr // in sm.
by rewrite mulrDr mulr1 [step p*M]mulrC in sm; lra.
Qed.
End FitAverageDerivative.
