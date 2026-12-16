(** OpenAI (2026), Lemma 7.1. Linearity and passage to the limit in cube averages *)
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitAverage FitAction.

Section FitAverageAction.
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


(** Source for [aer_fit_average_constant]: blueprint eq:ce:inverse.
    Every sufficiently fine mesh average has the prescribed value. *)
Lemma aer_fit_average_constant z : limit (fun _ => z) z.
Proof.
move=> e ep; exists 1%N=> p le.
by rewrite aer_fit_mesh_constant // subrr (real_seminorm_zero gn.1).
Qed.

(** Source for [aer_fit_average_linear]: blueprint eq:ce:inverse.
    Addition and scalar multiplication commute with every finite sum. *)
Lemma aer_fit_average_linear : aer_fit_linear_action limit.
Proof.
split; first exact: aer_fit_average_constant.
- move=> f g a b fa gb e ep.
  have half : 0 < e/2 by lra.
  have [n near] := fa _ half.
  have [k close] := gb _ half.
  exists (maxn n k)=> p le.
  have l := near p (leq_trans (leq_maxl n k) le).
  have r := close p (leq_trans (leq_maxr n k) le).
  rewrite /avg big_split /= mulrDl opprD addrACA.
  apply: le_lt_trans (real_seminorm_triangle gn.1 _ _) _.
  by rewrite [e]splitr; exact (ltrD l r).
move=> z f a fa e ep.
have lp := complex_modulus_ge0 z.
have step : 0 < N z+1 by lra.
have [n near] := fa _ (divr_gt0 ep step).
exists n=> p le.
have small := near p le.
rewrite ltr_pdivlMr // in small.
rewrite /avg -mulr_sumr -mulrA -mulrBr complex_modulus_mul.
have nz := complex_modulus_ge0 (avg p f-a).
rewrite mulrDr mulr1 [N _*N z]mulrC in small.
by rewrite -/(avg p f); lra.
Qed.

(** Source for [aer_fit_average_order]: blueprint eq:ce:inverse.
    Pass an inequality between the norms of two finite means
    to their limits. *)
Lemma aer_fit_average_order f g a b M :
  limit f a -> limit g b -> 0 <= M ->
  (forall n, (0 < n)%N -> N (avg n f) <= M*N (avg n g)) ->
  N a <= M*N b.
Proof.
move=> fa gb mp bd.
rewrite leNgt; apply/negP=> gt.
pose e := N a-M*N b.
have ep : 0 < e by rewrite /e subr_gt0.
have sp : 0 < M+1 by lra.
have dp := divr_gt0 ep sp.
have [n near] := fa _ dp.
have [k close] := gb _ dp.
pose p := (maxn n k).+1.
have l := near p (leqW (leq_maxl n k)).
have r := close p (leqW (leq_maxr n k)).
have lo := real_seminorm_triangle gn.1 (a-avg p f) (avg p f).
rewrite subrK (real_seminorm_subtract gn.1) in lo.
have hi := real_seminorm_triangle gn.1 (avg p g-b) b.
rewrite subrK in hi.
have le := le_trans (bd p (ltn0Sn _)) (ler_wpM2l mp (le_trans hi (lerD (ltW r) (le_refl _)))).
have eqn := divfK (lt0r_neq0 sp) e.
rewrite mulrDr mulr1 [e/_*M]mulrC in eqn.
rewrite mulrDr in le.
rewrite /e in eqn le l.
by lra.
Qed.

(** Source for [aer_fit_average_bound]: blueprint eq:ce:inverse.
    On a cube the normalised integral has norm one. *)
Lemma aer_fit_average_bound f a M :
  limit f a -> 0 <= M -> (forall x, cube x -> N (f x) <= M) ->
  N a <= M.
Proof.
move=> fa mp bound.
have le : N a <= M*N 1.
  apply: (aer_fit_average_order fa (aer_fit_average_constant 1) mp)=> n np.
  rewrite aer_fit_mesh_constant // -[1](@rmorph1 _ _ emb) complex_modulus_real normr1 mulr1.
  exact (aer_fit_mesh_bound np bound).
by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1 mulr1 in le.
Qed.

(** Source for [aer_fit_average_unique]: blueprint eq:ce:inverse.
    Two limits of the same means coincide. *)
Lemma aer_fit_average_unique f a b :
  limit f a -> limit f b -> a = b.
Proof.
move=> fa fb.
have le : N (a-b) <= 0.
  apply: (aer_fit_average_bound (aer_fit_action_subtract aer_fit_average_linear fa fb))=> // x cx.
  by rewrite subrr (real_seminorm_zero gn.1).
case: (eqVneq a b)=> // ne.
have neq : a-b != 0 by rewrite subr_eq0.
by have := complex_modulus_gt0 neq; rewrite (le_gtF le).
Qed.
End FitAverageAction.
