(** Giusti (2003), Lemma 2.3, (2.31)–(2.36), pp. 59–60.
    Recenter the original field on each cube. The oscillation after
    further recentering on a child agrees with the child's own field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueHaar EuclideanLebesgueDimensions MeasureUP MeasureBasic
  RealNormUP NormMetric VectorDaniellHypotheses MeasureIntegralUP
  MeasureIntegralUniqueness MeasureSubsetIntegral MeasureVectorIntegralUP
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP.
From Giusti2003 Require Import CalderonZygmundCellMeans.
From Giusti2003 Require Import JohnNirenbergCubes JohnNirenbergCellMeans
  JohnNirenbergCellOscillation JohnNirenbergCellMarkov.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanField.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable root : set E.
Local Notation S := (giusti_jn_cube root).
Local Notation Q := (@giusti_jn_cube_domain R n root).
Local Notation m := (@giusti_jn_cube_mass R n root).
Variable W : lmodType R.
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Hypothesis hSep : is_separable_normed_space hN.
Local Notation T := (real_norm_metric_space hN).
Local Notation VecInt u y := (is_measure_vector_integral Leb (partial_function_total (u : E -> T)) y).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation cut := (@giusti_jn_vector_cutoff R E W).
Local Notation J g A := (giusti_calderon_zygmund_integral Leb g A).
Variable u : E -> W.
Hypothesis hU : is_measure_summable Leb (real_total_integrand (fun x => N (u x))).
Variable y : S -> W.
Hypothesis hY : forall s, VecInt (cut (Q s) u) (y s).

Definition giusti_jn_average s := (m s)^-1 *: y s.
Definition giusti_jn_centered s := cut (Q s) (fun x => u x - giusti_jn_average s).
Definition giusti_jn_centered_length s x := N (giusti_jn_centered s x).
Definition giusti_jn_oscillation s := J (giusti_jn_centered_length s) (Q s).
Definition giusti_jn_tail s (sigma : R) :=
  Leb [set x | Q s x /\ sigma < giusti_jn_centered_length s x].
Local Notation avg := giusti_jn_average.
Local Notation v := giusti_jn_centered.
Local Notation g := giusti_jn_centered_length.
Local Notation osc := giusti_jn_oscillation.
Local Notation tail := giusti_jn_tail.

Lemma giusti_2_3_centered_summable s : is_measure_summable Leb (real_total_integrand (g s)).
Proof.
have [b [hb _]] := @giusti_2_3_cell_shifted_norm R E W N hN Leb hLeb hSep
  (Q s) (m s) u (y s) (avg s) (giusti_jn_cube_measure s).1
  (giusti_jn_cube_measure s).2 hU (hY s).
by exists b.
Qed.

Lemma giusti_2_3_centered_nonnegative s : 0 <= osc s.
Proof.
exact: (@giusti_2_10_integral_nonnegative R E Leb hLeb (g s)
  (giusti_2_3_centered_summable s) (fun x => real_seminorm_nonnegative hN.1 (v s x))
  (Q s) (giusti_jn_cube_measure s).1).
Qed.

Lemma giusti_2_3_centered_integral s : Int (g s) (osc s).
Proof.
have hI := @giusti_2_10_cutoff_integral R E Leb hLeb (g s) (giusti_2_3_centered_summable s)
  (Q s) (giusti_jn_cube_measure s).1.
have e : giusti_calderon_zygmund_cutoff (g s) (Q s) = g s.
  apply: funext=> x; case: (pselect (Q s x))=> hx.
  - exact: (@giusti_2_10_cutoff_on R E (g s) (Q s) x hx).
  rewrite (@giusti_2_10_cutoff_off R E (g s) (Q s) x hx).
  rewrite /giusti_jn_centered_length /giusti_jn_centered /giusti_jn_vector_cutoff.
  case: (pselect (Q s x))=> hX.
  - exact: False_ind _ (hx hX).
  by rewrite (real_seminorm_zero hN.1).
by rewrite -e.
Qed.

Lemma giusti_2_3_centered_tail_markov s sigma :
  0 < sigma -> (tail s sigma <= (osc s/sigma)%:E)%E.
Proof.
move=> hSig.
have hI := @giusti_2_10_integral_on_cell R E Leb hLeb (g s) (giusti_2_3_centered_summable s)
  (Q s) (giusti_jn_cube_measure s).1.
exact: (@giusti_2_3_cell_chebyshev R E Leb hLeb (Q s) (g s) (osc s) sigma hSig
  (fun x _ => real_seminorm_nonnegative hN.1 (v s x)) hI).
Qed.

Lemma giusti_2_3_centered_tail_size s sigma : (tail s sigma <= (m s)%:E)%E.
Proof.
rewrite -(giusti_jn_cube_measure s).2 /giusti_jn_tail.
apply: (@measure_mono R E Leb hLeb _ (Q s))=> x [hx _].
exact: hx.
Qed.

Lemma giusti_2_3_relative_child_mean s a : Q a `<=` Q s ->
  VecInt (cut (Q a) (v s)) (y a - m a *: avg s) /\
  (m a)^-1 *: (y a - m a *: avg s) = avg a - avg s.
Proof.
move=> hSub.
have [hI hEq] := @giusti_2_3_centered_child_mean R E W N hN Leb hLeb hSep
  (Q a) (m a) u (y a) (avg s) (giusti_jn_cube_mass_positive a)
  (giusti_jn_cube_measure a).1 (giusti_jn_cube_measure a).2 (hY a).
split; last exact: hEq.
have e : cut (Q a) (v s) = cut (Q a) (fun x => u x - avg s).
  apply: funext=> x; rewrite /giusti_jn_centered /giusti_jn_vector_cutoff.
  case: (pselect (Q a x))=> hx //.
  by case: (pselect (Q s x))=> // hNot; exfalso; apply: hNot; exact: hSub x hx.
by rewrite e.
Qed.

Lemma giusti_2_3_relative_child_center s a : Q a `<=` Q s ->
  forall x, Q a x -> v s x - (avg a - avg s) = v a x.
Proof.
move=> hSub x hx.
rewrite /giusti_jn_centered /giusti_jn_vector_cutoff.
case: (pselect (Q s x))=> hParent; last by exfalso; apply: hParent; exact: hSub x hx.
case: (pselect (Q a x))=> hChild //.
by rewrite opprB addrA subrK.
Qed.

Theorem giusti_2_3_relative_child_oscillation s a : Q a `<=` Q s ->
  N (avg a - avg s) <= giusti_calderon_zygmund_mean Leb (g s) (Q a) /\
  osc a <= 2 * J (g s) (Q a).
Proof.
move=> hSub.
have [hI hAverage] := giusti_2_3_relative_child_mean hSub.
have hMeas := (giusti_jn_cube_measure a).1.
have hMass := (giusti_jn_cube_measure a).2.
have hPos := giusti_jn_cube_mass_positive a.
split.
- rewrite -hAverage.
  exact: (@giusti_2_3_cell_mean_bound R E W N hN Leb hLeb (Q a) (m a)
    (v s) _ hPos hMass hMeas (giusti_2_3_centered_summable s) hI).
have [b [hb hBound]] := @giusti_2_3_cell_centered_norm R E W N hN Leb hLeb hSep
  (Q a) (m a) (v s) _ hPos hMass hMeas (giusti_2_3_centered_summable s) hI.
rewrite hAverage in hb.
have e : (fun x => N (cut (Q a) (fun x => v s x - (avg a-avg s)) x)) = g a.
  apply: funext=> x.
  rewrite /giusti_jn_centered_length /giusti_jn_vector_cutoff.
  case: (pselect (Q a x))=> hx.
  - by rewrite (@giusti_2_3_relative_child_center s a hSub x hx).
  rewrite /giusti_jn_centered /giusti_jn_vector_cutoff.
  by case: (pselect (Q a x))=> hA.
rewrite e in hb.
have hEq := EFin_inj (measure_integral_unique (giusti_2_3_centered_integral a) hb).
by rewrite hEq.
Qed.
End MeanField.
