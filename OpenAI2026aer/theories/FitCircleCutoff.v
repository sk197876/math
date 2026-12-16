(** OpenAI (2026), Lemma 7.1. A plateau in a prescribed subinterval of the period *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology set_interval normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ContactAction ContactInterval ContactPrimitive
  FitPhase FitCurve FitContinuous ContactPotential.
From Federer Require Import Hom NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLocalMaximum ScalarSmoothSequenceUP ScalarUnitCutoffUP
  ScalarUnitCutoffSealed CompactMaximum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section FitCircleCutoff.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation K := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation c := (@aer_fit_complex R).
Local Notation P := (@aer_fit_phase R).
Local Notation ct := (@aer_fit_continuous R).
Local Notation dc := (@aer_fit_derivative R).
Local Notation sc f := (continuous (f : line -> line)).
Local Notation len := (pi+pi).
Local Notation up := (pi+len).
Local Notation pp := (real_trigonometry_pi_positive basic).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation cut := (@ScalarUnitCutoff.value R).
Local Notation laws := (@ScalarUnitCutoff.laws R).

(** Source for [aer_fit_transition_derivatives]: blueprint eq:ce:inverse.
    Translate and dilate the ordinary scalar derivative
    sequence of the unit cutoff. *)
Lemma aer_fit_transition_derivatives b w :
  exists U : nat -> R -> R,
    (forall x, U 0%N x = cut ((x-b)/w)) /\
    forall j t, D (U j) t (U j.+1 t).
Proof.
have [F [f0 der]] := @ScalarUnitCutoff.smooth_derivatives R.
pose p x := (x-b)/w.
exists (fun j x => (w^-1)^+j*F j (p x)); split.
- by move=> x; rewrite expr0 mul1r f0.
move=> j t.
have dp : D p t w^-1.
  have id := @scalar_slope_actual_derivative R 1 t.
  have same : (fun x : R => 1*x) = (fun x => x) by apply: funext=> x; rewrite mul1r.
  rewrite same in id.
  have d0 := has_real_curve_derivative_subtract id (@aer_contact_constant_derivative R b t).
  have h := real_curve_derivative_scale w^-1 d0.
  have eqn : (fun x => w^-1*(x-b)) = p by apply: funext=> x; rewrite /p mulrC.
  by rewrite eqn subr0 mulr1 in h.
have du := real_curve_derivative_from_differential (der j (p t)).
have next := real_curve_derivative_compose dp du.
rewrite exprSr -mulrA.
exact (real_curve_derivative_scale _ next).
Qed.

(** Source for [aer_fit_cutoff_zero]: blueprint eq:ce:inverse.
    Where the first function vanishes on an open set,
    every successive derivative vanishes. *)
Lemma aer_fit_cutoff_zero (U : nat -> R -> R) b c :
  (forall j t, D (U j) t (U j.+1 t)) ->
  (forall t, t < b \/ c < t -> U 0%N t = 0) ->
  forall j t, t < b \/ c < t -> U j t = 0.
Proof.
move=> der off; elim=> [|j ih] t hit; first exact (off _ hit).
have peak : exists r : R, 0 < r /\ forall h, `|h| < r -> U j (t+h) <= U j t.
  rewrite (ih _ hit); case: hit=> high.
  - exists (b-t); split; first by rewrite subr_gt0.
    move=> h small; rewrite (ih (t+h)) ?lexx //.
    left; by have := le_lt_trans (ler_norm _) small; lra.
  exists (t-c); split; first by rewrite subr_gt0.
  move=> h small; rewrite (ih (t+h)) ?lexx //.
  right; move: small; rewrite ltr_norml=> /andP[low _]; by lra.
have step := real_curve_derivative_full_differential (der j t).
have zero := norm_differential_local_maximum_zero GA step peak 1.
change (1*U j.+1 t = 0) in zero.
by rewrite mul1r in zero.
Qed.

(** Source for [aer_fit_cutoff_bound]: blueprint eq:ce:inverse.
    Compactness gives a simultaneous bound on any fixed finite
    set of ordinary derivatives. *)
Lemma aer_fit_cutoff_bound (U : nat -> R -> R) d :
  (forall j t, D (U j) t (U j.+1 t)) ->
  exists M, 0 < M /\ forall j, (j <= d)%N ->
    forall t, pi <= t <= up -> `|U j t| <= M.
Proof.
move=> der.
have order : pi <= up by rewrite lerDl addr_ge0 ?(ltW pp).
pose I0 := [set x : line | (x : R) \in `[pi,up]].
have ne : I0 !=set0 by exists pi; rewrite /I0 /mkset in_itv /= lexx.
have bound j : exists M, 0 < M /\ forall t, pi <= t <= up -> `|U j t| <= M.
  have cu : sc (U j) by move=> x; exact (real_derivative_continuous_at (der j x)).
  have real0 : continuous (fun t : line => (`|t| : R^o)) by exact: norm_continuous.
  have norm : continuous (fun x : line => (`|U j x| : R^o)).
    move=> t; exact (continuous_comp (cu t) (real0 _)).
  have [y [_ cap]] := continuous_compact_maximum ne (@segment_compact R pi up) norm.
  exists (1+ `|U j y|); split.
  - by apply: lt_le_trans ltr01 _; rewrite lerDl normr_ge0.
  move=> t hit; have it : I0 t by rewrite /I0 /mkset in_itv.
  apply: le_trans (cap t it) _; by rewrite lerDr ler01.
elim: d=> [|d ih].
- have [M [mp cap]] := bound 0%N.
  by exists M; split=> // j; rewrite leqn0=> /eqP->.
have [A [ap cap]] := ih.
have [B [bp high]] := bound d.+1.
exists (A+B); split; first exact (addr_gt0 ap bp).
move=> j; rewrite leq_eqVlt=> /orP[/eqP->|low] t hit.
- by apply: le_trans (high t hit) _; rewrite lerDr ltW.
by apply: le_trans (cap j low t hit) _; rewrite lerDl ltW.
Qed.

(** Source for [aer_fit_circle_cutoff]: blueprint eq:ce:inverse.
    The cutoff and its derivatives vanish at both ends of the
    period. It equals one on the prescribed closed interval. *)
Theorem aer_fit_circle_cutoff (l r w : R) d :
  pi < l -> 0 < w -> l+w <= r -> r+w < up ->
  exists (U : nat -> R -> C) M, [/\ 0 < M,
    (forall j, (j <= d)%N -> ct (U j) /\
      (forall t, pi <= t <= up -> N (U j t) <= M)),
    (forall j, U j pi = 0 /\ U j up = 0),
    (forall j t, dc (U j) t (U j.+1 t)) &
    forall t, [/\ (t <= l \/ r+w <= t -> U 0%N t = 0),
      (l+w <= t <= r -> U 0%N t = 1) & N (U 0%N t) <= 1] ].
Proof.
move=> left wp mid right.
have [F [f0 df]] := aer_fit_transition_derivatives r w.
have [G [g0 dg]] := aer_fit_transition_derivatives l w.
pose u j x := F j x-G j x.
have du j t : D (u j) t (u j.+1 t) :=
  has_real_curve_derivative_subtract (df j t) (dg j t).
have off t (hit : t <= l \/ r+w <= t) : u 0%N t = 0.
  rewrite /u f0 g0; case: hit=> h.
  - by rewrite !(@scalar_unit_cutoff_lower _ _ laws) ?subrr // ler_pdivrMr // mul0r; lra.
  by rewrite !(@scalar_unit_cutoff_upper _ _ laws) ?subrr // ler_pdivlMr // mul1r; lra.
have zero := aer_fit_cutoff_zero du (fun t (hit : t < l \/ r+w < t) =>
  off t (or_ind (fun h => or_introl (ltW h)) (fun h => or_intror (ltW h)) hit)).
have [M [mp cap]] := aer_fit_cutoff_bound d du.
exists (fun j t => emb (u j t)), M; split=> //.
- move=> j jd; split.
  + apply: aer_fit_derivative_continuous=> x; exists (emb (u j.+1 x)).
    exact (aer_fit_embedded_derivative (du j x)).
  by move=> t ht; rewrite complex_modulus_real; exact (cap j jd t ht).
- by move=> j; rewrite (zero j _ (or_introl left)) (zero j _ (or_intror right)) rmorph0.
- move=> j t; exact (aer_fit_embedded_derivative (du j t)).
move=> t; split.
- by move=> hit; rewrite (off _ hit) rmorph0.
- move/andP=> [lo hi].
  have tl : 1 <= (t-l)/w by rewrite ler_pdivlMr // mul1r; lra.
  have tr : (t-r)/w <= 0 by rewrite ler_pdivrMr // mul0r subr_le0.
  by rewrite /u f0 g0 (scalar_unit_cutoff_lower laws tr)
    (scalar_unit_cutoff_upper laws tl) subr0 rmorph1.
rewrite /u f0 g0 complex_modulus_real ler_norml.
have /andP[h1 h2] := scalar_unit_cutoff_bounds laws ((t-l)/w).
have /andP[h3 h4] := scalar_unit_cutoff_bounds laws ((t-r)/w).
by apply/andP; split; lra.
Qed.
End FitCircleCutoff.
