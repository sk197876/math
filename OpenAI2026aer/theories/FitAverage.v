(** OpenAI (2026), Lemma 7.1. Existence of the integral on the period cube *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations RealTrigonometryUP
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh.

Section FitAverage.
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


(** Source for [aer_fit_average]: blueprint eq:ce:inverse.
    Use the limit of midpoint sums, normalised so that the mean
    of the constant function one is one. *)
Definition aer_fit_average (f : E -> C) z :=
  forall e : R, 0 < e -> exists n : nat, forall p, (n <= p)%N ->
    N (avg p f-z) < e.
Local Notation limit := aer_fit_average.

(** Source for [aer_fit_mesh_small]: blueprint eq:ce:inverse.
    Choose a grid size which works also for every larger grid. *)
Lemma aer_fit_mesh_small d : 0 < d ->
  exists n, (0 < n)%N /\ forall p, (n <= p)%N -> pi/p%:R <= d.
Proof.
move=> dp.
have pos := divr_gt0 pp dp.
pose n := Num.Def.archi_bound (pi/d).
have hi : pi/d < n%:R := archi_boundP (ltW pos).
have np : (0 < n)%N by have := lt_trans pos hi; rewrite ltr0n.
exists n; split=> // p le.
have pp0 : 0 < (p%:R:R) by rewrite ltr0n; exact (leq_trans np le).
rewrite ler_pdivrMr // mulrC -ler_pdivrMr //.
by apply: le_trans (ltW hi) _; rewrite ler_nat.
Qed.

(** Source for [aer_fit_mesh_cauchy]: blueprint eq:ce:inverse.
    Compare two grids through their common refinement. *)
Lemma aer_fit_mesh_cauchy f d e n p :
  (0 < n)%N -> (0 < p)%N -> pi/n%:R <= d -> pi/p%:R <= d ->
  (forall x y, cube x -> cube y ->
    (forall h, `|x h-y h| <= d) -> N (f x-f y) <= e) ->
  N (avg n f-avg p f) <= e+e.
Proof.
move=> np pp0 n0 p0 bound.
have n1 : N (avg (n* p)%N f-avg n f) <= e.
  apply: aer_fit_mesh_error np pp0 _=> x y cx cy le.
  exact (bound _ _ cx cy (fun h => le_trans (le h) n0)).
have p1 : N (avg (n* p)%N f-avg p f) <= e.
  rewrite mulnC; apply: aer_fit_mesh_error pp0 np _=> x y cx cy le.
  exact (bound _ _ cx cy (fun h => le_trans (le h) p0)).
rewrite (real_seminorm_subtract gn.1) in n1.
apply: le_trans _ (lerD n1 p1).
have eqn : avg n f-avg p f = (avg n f-avg (n* p)%N f)+(avg (n* p)%N f-avg p f) by ring.
rewrite eqn; exact: (real_seminorm_triangle gn.1).
Qed.

(** Source for [aer_fit_average_exists]: blueprint eq:ce:inverse.
    Uniform continuity on the open cube suffices since only
    the oscillation within each subcube enters the estimate. *)
Theorem aer_fit_average_exists f :
  (forall e, 0 < e -> exists d, 0 < d /\ forall x y, cube x -> cube y ->
    (forall h, `|x h-y h| <= d) -> N (f x-f y) <= e) ->
  exists z, limit f z.
Proof.
move=> uniform.
pose tail := fun n : nat => [set p : nat | (n <= p)%N].
pose D := filter_from setT tail.
have FF : Filter D.
  apply: filter_from_filter; first by exists 0%N.
  move=> n p _ _; exists (maxn n p)=> // q h; split.
  - exact (leq_trans (leq_maxl n p) h).
  exact (leq_trans (leq_maxr n p) h).
have PF : ProperFilter D.
  apply: filter_from_proper FF _=> n _; exists n; exact: leqnn.
pose s : nat -> real_norm_metric_space gn := fun n => avg n f.
have PS : ProperFilter (s @ D) := @fmap_proper_filter _ _ s D PF.
have CS : cauchy (s @ D).
  apply: cauchy_exP=> e ep.
  have q0 : 0 < e/4 by lra.
  have [d [dp bd]] := uniform _ q0.
  have [n [np close]] := aer_fit_mesh_small dp.
  exists (s n); exists n=> // p np0.
  have le := aer_fit_mesh_cauchy np (leq_trans np np0)
    (close n (leqnn _)) (close p np0) bd.
  rewrite ballEmdist /=.
  change (N (s n-s p) < e).
  apply: le_lt_trans le _; by lra.
have [z hit] := complete PS CS.
exists z=> e ep.
have [n _ last] := (cvg_ballP _ _).1 hit e ep.
exists n=> p np.
have close := last p np.
rewrite ballEmdist /= in close.
rewrite (real_seminorm_subtract gn.1).
exact close.
Qed.
End FitAverage.
