(** Federer (1969), 4.2.26, pp. 424 and 431. Compact
    neighbourhoods of the finite cuts of the cubical weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology num_normedtype.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  NormBoundedLinearTopology VectorSetSum EuclideanClosedSupportTube
  RealMetricBackground LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  CurrentLipschitzCompactImage CurrentCompactTubeIndex
  CurrentCompactClosedTubeInside
  FlatChainsModNuSublevelLevels.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationCutoffGeometry.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Local Notation tube := (@euclidean_closed_support_tube R n).
Variable K CC : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Variable u : X -> R.
Hypothesis hLip : @is_metric_lipschitz R XT (real_line_metric R) setT u.
(** Source for [hCont]: Federer 4.2.26, p. 431,
    the cubical retraction weight is continuous. *)
Let hCont : continuous (u : XT -> real_line_metric R) :=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation G := (@nu_level_ge_index R n Full u hLip K r).

(** Source for [nu_deformation_cutoff_compact_neighbourhood]:
    a compact cut at a positive level has a compact
    neighbourhood strictly above half that level. The
    separation is for the localisation bound of Federer
    4.2.26, p. 424, applied to the deformation on p. 431. *)
Lemma nu_deformation_cutoff_compact_neighbourhood :
  exists (J : Index) (b : R),
    0 < b /\
    (forall x, car G x -> Int (car J) x) /\
    (forall x, car J x -> car CC x /\ r / 2 <= u x) /\
    (forall x y, ~ car J x -> car G y -> b <= NX (x - y)).
Proof.
have hHalf : r / 2 < r by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
pose W := (car CC : set XT)° `&` [set x : XT | r / 2 < u x].
have hO : @open XT W.
  apply: openI.
  - exact: open_interior.
  exact: ((@continuousP XT (real_line_metric R) _).1 hCont _ (@open_gt R (r /
  2))).
have hW x : W x -> Int W x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: open_nbhs_nbhs (conj hO hx).
have hGW : car G `<=` W.
  move=> x [hx hLevel]; split.
    change (nbhs (x : XT) (car CC)).
    exact ((@norm_domain_interior_neighbourhood R X NX hNX (car CC) x).1
      (@hKC x hx)).
  exact: lt_le_trans hHalf hLevel.
pose GW := @current_compact_index_in_open R n Full W G hGW.
have [b [hb hTube]] := @current_compact_closed_tube_inside_exists R n W hW GW.
pose J := @current_compact_closed_tube_index R n Full G b (fun _ _ => I).
exists J, b; split=> //.
split.
  move=> x hx; exists b; split=> // h hh.
  change (tube (car G) b (x+h)).
  rewrite /euclidean_closed_support_tube.
  by apply/vector_set_sum_membership; exists x, h; split=> //; split=> //;
    rewrite /= ltW.
split.
  move=> x hx.
  have [hCC hValue] := hTube x hx.
  by split; [exact: interior_subset hCC | exact: ltW hValue].
move=> x y hx hy; rewrite leNgt; apply/negP=> hlt; apply: hx.
change (tube (car G) b x).
rewrite /euclidean_closed_support_tube.
apply/vector_set_sum_membership; exists y, (x-y); split=> //.
by split; [rewrite /= ltW|rewrite addrC subrK].
Qed.
End NuDeformationCutoffGeometry.
