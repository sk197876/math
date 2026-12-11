(** Federer (1969), 4.5.8, p. 481: the cutoff forms have compact
    support.  For compact K in R^n and r >= 0 the set
    p^{-1}(K) /\ {x : |Y_{n+1}(x)| <= r} lies in a compact subset of
    R^{n+1}, so a smooth form on R^{n+1} vanishing off this set belongs
    to D(R^{n+1}) (4.1.1, p. 344).  This is used for the forms
    (beta_j o Y_{n+1}) p^# psi, whose support lies in
    p^{-1}(spt psi) /\ {x : |Y_{n+1}(x)| <= 2 j}.  Supplied proof
    detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct MetricClosedBalls
  EuclideanBlockCoordinates EuclideanBlockLinearMaps
  SubmanifoldCompactChartExistence EuclideanClosedSupportTubeNorm
  LinearSubspaceRepresentationUP SmoothCompactSet SmoothFunctionSpaceUP
  SmoothFunctionSupport SmoothTestSubspaces SmoothTestSpaces
  AlternatingForms CurrentCoefficientNorms CurrentSpaces
  NormalTopCutoffBound NormalTopSlab NormalTopSlabForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopCutoffSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I1 := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation E m := (@current_smooth_space R h2 (n + 1) setT hU m).
Local Notation ev m := (@current_smooth_value R h2 (n + 1) setT hU m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation DTX m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).

(** Source for [normal_top_slab_cylinder_compact]: p^{-1}(K) /\
    {x : |Y_{n+1}(x)| <= r} is contained in a compact subset of
    R^{n+1} for compact K in R^n, as needed for the support of
    (beta_j o Y_{n+1}) p^# psi in Federer 4.5.8, p. 481 (2.6.5,
    p. 120).  Supplied proof detail. *)
Lemma normal_top_slab_cylinder_compact (K : set VT) (r : R) : compact K ->
  exists Kc : set X, @compact XT Kc /\
    forall x : X, (set_val @` K) (p x : ZT) -> `|Y x| <= r -> Kc x.
Proof.
move=> hK.
have hA : @compact IZ (set_val @` K : set ZT).
  apply/(inner_norm_compact_topology_iff (@euclidean_inner_productP R n)).
  apply: continuous_compact hK; apply: continuous_subspaceT => x.
  exact: initial_continuous.
have hB := @euclidean_inner_closed_ball_compact R 1 0 r.
have hAB := compact_setX hA hB.
pose J := @euclidean_block_join R n 1.
exists (J @` ((set_val @` K : set IZ) `*` metric_closed_ball (0 : I1) r)).
split.
  apply/(inner_norm_compact_topology_iff
    (@euclidean_inner_productP R (n + 1))).
  apply: continuous_compact hAB; apply: continuous_subspaceT => z.
  exact: euclidean_block_join_continuous.
move=> x hx hr; exists (euclidean_block_split x); last first.
  exact: euclidean_block_splitK.
split; first exact: hx.
rewrite /metric_closed_ball /=.
change (inner_norm (@euclidean_inner_productP R 1)
  (0 - (euclidean_block_split x).2) <= r).
rewrite sub0r normal_top_line_norm !ffunE normrN.
by rewrite -normal_top_height_value.
Qed.

(** Source for [normal_top_test_lift]: a form of E^m(R^{n+1}) vanishing
    off p^{-1}(K) /\ {x : |Y_{n+1}(x)| <= r}, K compact, belongs to
    D^m(R^{n+1}), Federer 4.1.1, p. 344, as used for the cutoff forms
    of 4.5.8, p. 481.  Supplied proof detail. *)
Lemma normal_top_test_lift m (F : E m) (K : set VT) (r : R) : compact K ->
  (forall x : X, ev m F x != 0 -> (set_val @` K) (p x : ZT) /\
    `|Y x| <= r) ->
  exists th : DTX m, smooth_test_inclusion (hE m) th = F.
Proof.
move=> hK hF.
have [Kc [hKc hin]] := normal_top_slab_cylinder_compact r hK.
pose Ks := @Build_smooth_compact_set R X NX hNX setT Kc (fun _ _ => I) hKc.
apply: (subspace_representation_full (smooth_test_space_laws (hE m))).
exists Ks; apply/(smooth_function_compact_support_iff (hE m) Ks F) => x hx.
case: (eqVneq (ev m F x) 0) => // hne.
by have [hp hy] := hF x hne; case: hx; exact: hin.
Qed.

End NormalTopCutoffSupport.
