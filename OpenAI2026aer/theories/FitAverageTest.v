(** OpenAI (2026), Lemma 7.1. Testing a Fourier series against local weights *)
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitAverage FitAction FitAverageAction FitAverageSeries FitValueSum.

Section FitAverageTest.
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


(** Source for [aer_fit_average_test]: blueprint eq:ce:inverse.
    If all the moments vanish, the function is also orthogonal
    to every absolutely convergent Fourier series. *)
Lemma aer_fit_average_test f M a t A :
  0 <= t -> W t a A -> 0 <= M ->
  (forall x, cube x -> N (f x) <= M) ->
  (forall k, limit (fun x => f x*phase k x) 0) ->
  limit (fun x => f x*V a x) 0.
Proof.
move=> tp ac mp bd moments.
apply: aer_fit_average_uniform=> e ep.
have step : 0 < M+1 by lra.
have small := divr_gt0 ep step.
have [D hit] := @aer_fit_synthesis_limit R _ E a phase A
  (@aer_fit_character_modulus R m) (aer_fit_wiener_absolute tp ac) _ small.
pose g k x := a k*(f x*phase k x).
exists (fun x => \sum_(k <- D) g k x); split.
- have [_ _ scale] := (@aer_fit_average_linear R m).
  have ok k : limit (g k) (0:C) by have := scale (a k) _ _ (moments k); rewrite mulr0.
  have := aer_fit_action_sum (@aer_fit_average_linear R m) D ok.
  by rewrite big1_fset.
move=> x cx.
have same : (\sum_(k <- D) g k x) = f x*(\sum_(k <- D) a k*phase k x).
  by rewrite mulr_sumr; apply: eq_bigr=> k _; rewrite /g mulrCA.
rewrite same -mulrBr complex_modulus_mul.
apply: le_trans (ler_wpM2r (complex_modulus_ge0 _) (bd x cx)) _.
apply: le_trans (ler_wpM2l mp (ltW (hit D (fsubset_refl _) x))) _.
rewrite -[e in _ <= e](divfK (lt0r_neq0 step)).
by rewrite mulrC ler_pM2l // lerDl.
Qed.

(** Source for [aer_fit_average_weight]: blueprint eq:ce:inverse.
    If a nonnegative function bounds the modulus pointwise,
    its average bounds the modulus of the average. *)
Lemma aer_fit_average_weight f g a b M :
  limit f a -> limit g b -> 0 <= M ->
  (forall x, cube x -> emb (N (g x)) = g x) ->
  (forall x, cube x -> N (f x) <= M*N (g x)) ->
  N a <= M*N b.
Proof.
move=> fa gb mp pos bd.
apply: (aer_fit_average_order fa gb mp)=> n np.
have same : (\sum_(j : F0 n) g (node j)) =
    emb (\sum_(j : F0 n) N (g (node j))).
  by rewrite rmorph_sum; apply: eq_bigr=> j _; rewrite (pos _ (@aer_fit_node_inside R m n j)).
have sign : 0 <= \sum_(j : F0 n) N (g (node j))
  by apply: sumr_ge0=> i _; exact: complex_modulus_ge0.
rewrite /avg same !complex_modulus_mul complex_modulus_real (ger0_norm sign) mulrA.
apply: (ler_wpM2r (complex_modulus_ge0 _)).
apply: le_trans (real_seminorm_sum gn.1 _) _.
rewrite mulr_sumr; apply: ler_sum=> j _; exact (bd _ (@aer_fit_node_inside R m n j)).
Qed.

(** Source for [aer_fit_average_positive]: blueprint eq:ce:inverse.
    A nonnegative series which is nonzero somewhere has
    positive mean. Indeed the mean bounds every coefficient. *)
Lemma aer_fit_average_positive a t A x :
  0 <= t -> W t a A -> (forall y, cube y -> emb (N (V a y)) = V a y) ->
  V a x != 0 -> 0 < N (a 0).
Proof.
move=> tp ac pos nz.
have mean : limit (V a) (a 0).
  have eqn : (fun y => V a y*phase (-0) y) = V a.
    apply: funext=> y; rewrite oppr0 /phase big1 ?aer_fit_phase_zero ?mulr1 //.
    by move=> i _; rewrite ffunE mul0r.
  by have := aer_fit_average_series 0 tp ac; rewrite eqn.
case: (eqVneq (a 0) 0)=> [eqn|ne]; last exact: complex_modulus_gt0.
have none : a = fun _ => 0.
  apply: funext=> h.
  have le : N (a h) <= 1*N (a 0).
    apply: (aer_fit_average_weight (aer_fit_average_series h tp ac) mean ler01 pos)=> y _.
    by rewrite complex_modulus_mul aer_fit_character_modulus mulr1 mul1r.
  rewrite eqn (real_seminorm_zero gn.1) mulr0 in le.
  case: (eqVneq (a h) 0)=> // hn.
  by have := complex_modulus_gt0 hn; rewrite (le_gtF le).
by move: nz; rewrite none aer_fit_value_zero eqxx.
Qed.
End FitAverageTest.
