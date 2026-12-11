(** Federer (1969), 4.1.28, p. 385:
    trim a mass approximation to the actual support.
    These supporting smooth cutoffs take values in [0,1],
    equal one on a neighbourhood of the original compact
    set, and eventually vanish at every point outside it.
    The construction uses only the earlier compact cutoff
    and distance laws. Empty compact sets are retained. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology NormOpenDomainLaws
  LinearBasis SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffSealed
  SmoothCutoffUnitRange CompactSupportFunctionUP MetricOpenThickening
  MetricOpenThickeningClosure MetricSetDistanceUP MetricSetDistanceSealed
  MetricSetDistanceBasic MetricSetDistanceClosure ExtendedRealReciprocalBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [smooth_compact_shrinking_cutoffs_exists]:
    supporting the restriction to f-inverse(spt T)
    in the proof of 4.1.28(3) implies (2),
    p. 385. The eventual stage depends on the
    point; no uniform convergence to a discontinuous
    characteristic function is asserted. *)
Theorem smooth_compact_shrinking_cutoffs_exists
    (R : realType) (X : lmodType R) (NX : X -> R) (hNX : is_real_norm NX)
    n (b : 'I_n -> X) (hb : is_basis b)
    (U : set X) (hU : forall x, U x -> norm_domain_interior NX U x)
    (K : smooth_compact_set hNX U) :
  exists chi : nat -> X -> R,
    (forall i, is_smooth_compact_cutoff hNX U (smooth_compact_carrier K) (chi i)) /\
    (forall i x, 0 <= chi i x <= 1) /\
    (forall x, ~smooth_compact_carrier K x ->
      exists N, forall i, (N <= i)%N -> chi i x = 0).
Proof.
pose M := real_norm_metric_space hNX.
pose A := smooth_compact_carrier K.
have hOpen : @open M U.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
pose r i : R := (i.+1%:R)^-1.
pose W i : set M := U `&` @metric_open_thickening R M A (r i).
have hW i : @open M (W i).
  exact: openI hOpen (@metric_open_thickening_open R M A (r i)).
have hKW i : A `<=` W i.
  move=> x hx; split; first exact: smooth_compact_in_domain K x hx.
  apply: (@metric_open_thickening_includes R M A (r i) _ x hx).
  by rewrite /r invr_gt0 ltr0n.
have hWi i : forall x, W i x -> norm_domain_interior NX (W i) x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX (W i) x).2.
  exact: open_nbhs_nbhs (conj (hW i) hx).
pose KW i := @Build_smooth_compact_set R X NX hNX (W i) A
  (hKW i) (smooth_compact_is_compact K).
have hChoice i : exists chi : X -> R,
    is_smooth_compact_cutoff hNX (W i) A chi /\ forall x, 0 <= chi x <= 1.
  pose q := @SmoothCompactCutoff.value R X NX hNX n b hb (W i) (KW i) (hWi i).
  have hQ := @SmoothCompactCutoff.laws R X NX hNX n b hb (W i) (KW i) (hWi i).
  have [psi [hPsi [hBounds _]]] := @smooth_cutoff_unit_range_exists
    R X NX hNX (W i) A q hQ.
  by exists psi.
pose chi i := projT1 (cid (hChoice i)).
have hChi i : is_smooth_compact_cutoff hNX (W i) A (chi i) :=
  (projT2 (cid (hChoice i))).1.
have hRange i : forall x, 0 <= chi i x <= 1 := (projT2 (cid (hChoice i))).2.
exists chi; split.
- move=> i; constructor.
  + exact: smooth_cutoff_class (hChi i).
  + exact: smooth_cutoff_compact (hChi i).
  + exact: subset_trans (smooth_cutoff_support_in_domain (hChi i)) (fun x hx => hx.1).
  + exact: smooth_cutoff_neighbourhood_plateau (hChi i).
- split; first exact: hRange.
  move=> x hx.
  have hZero i : ~W i x -> chi i x = 0.
    move=> hOff; apply: (@real_function_zero_off_support R M (chi i) x).
    move=> hSupport; exact: hOff (@smooth_cutoff_support_in_domain
      R X NX hNX (W i) A (chi i) (hChi i) x hSupport).
  case: (pselect (A !=set0))=> hNonempty.
  + pose d := @MetricSetDistance.value R M A hNonempty.
    have hD := @MetricSetDistance.laws R M A hNonempty.
    have hClosed : @closed M A :=
      compact_closed (@metric_hausdorff R M) (smooth_compact_is_compact K).
    have hPositive := @metric_set_distance_positive_outside_closed R M A d hD x hClosed hx.
    have [N hN] := @positive_reciprocal_nat_small R (d x) hPositive.
    exists N=> i hNi; apply: (@hZero i).
    move=> hWx.
    have hTube : @metric_open_thickening R M A (r i) x := hWx.2.
    have hDistance : d x < r i.
      by move: hTube; rewrite (@metric_open_thickening_distance R M A d (r i) hD).
    have hRadius : r i <= r N.
      rewrite /r lef_pV2.
      - by rewrite ler_nat -[N.+1]addn1 -[i.+1]addn1 leq_add2r.
      - change (0 < (i.+1%:R : R)); by rewrite ltr0n.
      - change (0 < (N.+1%:R : R)); by rewrite ltr0n.
    have hBad := lt_trans hDistance (le_lt_trans hRadius hN).
    by rewrite ltxx in hBad.
  + exists 0%N=> i _; apply: (@hZero i).
    move=> hWx.
    have [a ha _] : @metric_open_thickening R M A (r i) x := hWx.2.
    apply: hNonempty; by exists a.
Qed.
