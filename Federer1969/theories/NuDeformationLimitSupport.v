(** Federer (1969), 4.2.26, pp. 425, 427 and 431. Passing
    ordinary support bounds to the support of a modular limit,
    using the localized limit in the original compact factors. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  NormBoundedLinearTopology NormOpenDomainLaws HilbertFormCompactness
  SmoothCompactSet VectorSetSum EuclideanClosedSupportTube
  EuclideanClosedSupportTubeNorm CurrentCompactClosedTubeInside
  MetricSetDistanceSealed CurrentSpaces CurrentSupportGeometry
  IntegralCurrentClassesUP FlatChainsModNuCongruence FlatChainsModNuInterior
  FlatChainsModNuRepresentative FlatChainsModNuSize FlatChainsModNuSupportLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLimitSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation Int A x := (norm_domain_interior NX A x).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation Index := (smooth_compact_set hNX U).
Local Notation CT := (@current_space R h2 n U hU m).
Local Notation GIF := (@is_integral_flat_current R h2 n U hU m).
Local Notation IFIn E := (@is_integral_flat_current_supported_in R h2 n U hU
  m E).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation sptNu := (@nu_support R h2 n U hU nu m).
Local Notation Fnu E := (@nu_flat_size R h2 n U hU E nu m).
Variable CC : Index.
Variable W : CT.
Variable Y : nat -> CT.
Hypothesis hW : IFIn CC W.
Hypothesis hY : forall i, IFIn CC (Y i).
Hypothesis hLim : forall e : R, 0 < e -> exists N : nat, forall i,
  (N <= i)%N -> (Fnu CC (W - Y i) < e%:E)%E.

(** Source for [nu_deformation_limit_support_fixed_tube]:
    the localized modular limit of Federer 4.2.26, p. 425
    supplies a representative supported in each positive-radius
    compact tube of an eventual carrier of the sequence. *)
Lemma nu_deformation_limit_support_fixed_tube (G : Index) (b : R) :
  0 < b -> tube (smooth_compact_carrier G) b `<=` U ->
  (exists N, forall i, (N <= i)%N -> spt (Y i) `<=` smooth_compact_carrier G) ->
  sptNu W `<=` tube (smooth_compact_carrier G) b.
Proof.
move=> hb hUHG [N hGY].
pose H := @Build_smooth_compact_set R X NX hNX U
  (tube (smooth_compact_carrier G) b) hUHG
  (@euclidean_closed_support_tube_norm_compact R n _ b
    (smooth_compact_is_compact G)).
have hGH x : smooth_compact_carrier G x -> Int (smooth_compact_carrier H) x.
  move=> hx; exists b; split=> // h hh.
  change (tube (smooth_compact_carrier G) b (x + h)).
  apply/vector_set_sum_membership; exists x, h; split=> //.
  by split=> //; exact: ltW hh.
have hDist x y : U x -> ~ smooth_compact_carrier H x ->
    smooth_compact_carrier G y -> b <= NX (x - y).
  move=> _ hx hy; rewrite leNgt; apply/negP=> hlt; apply: hx.
  change (tube (smooth_compact_carrier G) b x).
  apply/vector_set_sum_membership; exists y, (x - y); split=> //.
  by split; [exact: ltW hlt | rewrite addrC subrK].
pose Z i := Y (N + i)%N.
have hZ i : IFIn CC (Z i) := hY _.
have hZG i : spt (Z i) `<=` smooth_compact_carrier G.
  apply: hGY; exact: leq_addr.
have hZLim e : 0 < e -> exists M : nat, forall i, (M <= i)%N ->
    (Fnu CC (W - Z i) < e%:E)%E.
  move=> he; have [M hM] := @hLim e he.
  exists M => i hi; apply: hM.
  exact: leq_trans hi (leq_addl N i).
have [S [hS hWS]] := @nu_flat_limit_localised R h2 n U hU nu CC G H m W Z b
  hW hZ hZG hGH hb hDist hZLim.
have hSF : GIF S by exists H.
have hSW := @nu_congruent_sym R h2 n U hU nu m W S hWS.
move=> x hx.
exact: (@nu_flat_support_in R h2 n U hU H m S hS x (hx S hSF hSW)).
Qed.

(** Source for [nu_deformation_limit_support_neighbourhoods]:
    supporting form of the localization in Federer 4.2.26, p. 425.
    If the approximants eventually lie in every open neighbourhood
    of a compact carrier, the modular limit is supported there. *)
Theorem nu_deformation_limit_support_neighbourhoods (K : Index) :
  (forall V : set X, (forall x, V x -> Int V x) ->
    smooth_compact_carrier K `<=` V ->
    exists N, forall i, (N <= i)%N -> spt (Y i) `<=` V) ->
  sptNu W `<=` smooth_compact_carrier K.
Proof.
move=> hTail x hx; apply: contrapT=> hxK.
pose V : set X := U `&` ~` [set x].
have hXopen : @open XT (~` [set x]).
  apply: closed_openC.
  exact: accessible_closed_set1
    (hausdorff_accessible (@metric_hausdorff R XT)) x.
have hV y : V y -> Int V y.
  move=> [hy hne].
  have hC : Int (~` [set x]) y.
    apply: (@norm_domain_interior_neighbourhood R X NX hNX _ y).2.
    exact: open_nbhs_nbhs (conj hXopen hne).
  exact: (@nu_flat_interior_meet R n U (~` [set x]) y (@hU y hy) hC).
have hKV : smooth_compact_carrier K `<=` V.
  move=> y hy; split; first exact: smooth_compact_in_domain K y hy.
  move=> hEq; apply: hxK.
  by rewrite -hEq.
pose KV := @Build_smooth_compact_set R X NX hNX V (smooth_compact_carrier K)
  hKV (smooth_compact_is_compact K).
have [b [hb hTubeV]] := @current_compact_closed_tube_inside_exists R n V
  hV KV.
have hb2 : 0 < b / 2 by rewrite divr_gt0 ?ltr0n.
have hBLe : b / 2 <= b by lra.
have hSmallU : tube (smooth_compact_carrier K) (b / 2) `<=` U.
  move=> y hy.
  have hLarger := @euclidean_closed_support_tube_mono R n _ _ _ _
    (fun z hz => hz) hBLe y hy.
  exact: (hTubeV y hLarger).1.
pose G := @Build_smooth_compact_set R X NX hNX U
  (tube (smooth_compact_carrier K) (b / 2)) hSmallU
  (@euclidean_closed_support_tube_norm_compact R n _ _
    (smooth_compact_is_compact K)).
have hTubeGV : tube (smooth_compact_carrier G) (b / 2) `<=` V.
  apply: subset_trans (@euclidean_closed_support_tube_nested R n
    (smooth_compact_carrier K) (b / 2) (b / 2)) _.
  by rewrite -splitr; exact: hTubeV.
pose IG := [set y | Int (smooth_compact_carrier G) y].
have hIG y : IG y -> Int IG y := @nu_flat_interior_open R n _ y.
have hKIG : smooth_compact_carrier K `<=` IG.
  move=> y hy; apply: (@nu_flat_tube_interior R n _ 0 (b / 2) y hb2).
  exact: (@euclidean_closed_support_tube_includes R n (smooth_compact_carrier K)
    0 (lexx _) y hy).
have [N hN] := hTail IG hIG hKIG.
have hTailG : exists N, forall i, (N <= i)%N ->
    spt (Y i) `<=` smooth_compact_carrier G.
  exists N => i hi y hy.
  exact: (@norm_domain_interior_member R X NX hNX _ y (hN i hi y hy)).
have hTubeGU : tube (smooth_compact_carrier G) (b / 2) `<=` U
  by move=> y /hTubeGV [].
have hxG := @nu_deformation_limit_support_fixed_tube G (b / 2)
  hb2 hTubeGU hTailG x hx.
have [_ hnx] := hTubeGV x hxG.
exact: hnx erefl.
Qed.
End NuDeformationLimitSupport.

Section NuDeformationLimitTubes.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation NT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hB).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables nu m : nat.
Local Notation CT := (@current_space R h2 n Full hFull m).
Local Notation IFIn E := (@is_integral_flat_current_supported_in R h2 n
  Full hFull m E).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation sptNu := (@nu_support R h2 n Full hFull nu m).
Local Notation Fnu E := (@nu_flat_size R h2 n Full hFull E nu m).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [nu_deformation_limit_support_tubes]: the support
    radius in (4.2.9)^nu, Federer 4.2.26, p. 431 and 4.2.9(4),
    p. 406, passes to the modular limit as the extra radii
    tend to zero. This also covers an empty carrier. *)
Theorem nu_deformation_limit_support_tubes (CC : smooth_compact_set hNX Full)
    (W : CT) (Y : nat -> CT) (A : set X) (r : R) (delta : nat -> R) :
  IFIn CC W -> (forall i, IFIn CC (Y i)) ->
  (forall e : R, 0 < e -> exists N : nat, forall i, (N <= i)%N ->
    (Fnu CC (W - Y i) < e%:E)%E) ->
  @compact NT A -> 0 <= r ->
  (forall e : R, 0 < e -> exists N : nat, forall i,
    (N <= i)%N -> delta i < e) ->
  (forall i, spt (Y i) `<=` tube A (r + delta i)) ->
  sptNu W `<=` tube A r.
Proof.
move=> hW hY hLim hA _ hDelta hSupport.
have hTube e : 0 < e -> sptNu W `<=` tube A (r + e).
  move=> he.
  have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
  pose G := @Build_smooth_compact_set R X NX hNX Full (tube A (r + e / 2))
    (fun _ _ => Logic.I) (@euclidean_closed_support_tube_norm_compact
      R n A (r + e / 2) hA).
  have [N hN] := hDelta _ he2.
  have hTailG : exists N, forall i, (N <= i)%N ->
      spt (Y i) `<=` smooth_compact_carrier G.
    exists N => i hi; apply: subset_trans (hSupport i) _.
    exact: (@euclidean_closed_support_tube_mono R n A A _ _
      (fun z hz => hz) (lerD (lexx r) (ltW (hN i hi)))).
  have hU : tube (smooth_compact_carrier G) (e / 2) `<=` Full
    by move=> x _.
  apply: subset_trans (@nu_deformation_limit_support_fixed_tube R h2 n Full
    hFull nu m CC W Y hW hY hLim G (e / 2) he2 hU hTailG) _.
  have hNest := @euclidean_closed_support_tube_nested R n A (r + e / 2) (e / 2).
  by rewrite -addrA -splitr in hNest.
case: (pselect (A = set0)) => [hEmpty | hNE].
  move=> x hx; have hx1 := hTube 1 ltr01 x hx.
  by rewrite hEmpty euclidean_closed_support_tube_empty in hx1.
have hNonempty : (A : set IT) !=set0.
  apply: contrapT=> h0; apply: hNE; apply/seteqP; split=> // x hx.
  by apply: h0; exists x.
pose d := @MetricSetDistance.value R IT A hNonempty.
have hClosed : @closed IT A.
  apply: compact_closed (@metric_hausdorff R IT) _.
  exact: (inner_norm_compact_topology_iff hB A).2 hA.
have hE a : tube A a = [set x | d x <= a] :=
  @euclidean_closed_support_tube_distance R n A d a hClosed hNonempty
    (@MetricSetDistance.laws R IT A hNonempty).
move=> x hx; rewrite hE /= leNgt; apply/negP=> hgt.
have hp : 0 < (d x - r) / 2 by rewrite divr_gt0 ?subr_gt0 ?ltr0n.
have hd := hTube _ hp x hx.
rewrite hE /= in hd.
have hlt : r + (d x - r) / 2 < d x by clear -hgt; lra.
by move: hd; rewrite leNgt hlt.
Qed.
End NuDeformationLimitTubes.
