(** Federer (1969), 4.3.11, p. 449: move the compact
    data to the full source space and restrict the result
    to the original open domain. The inclusion uses 4.1.15,
    p. 372, and restriction uses 4.1.7, pp. 357–359. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology NormRegularity
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CurrentSpaces CurrentDomain CurrentSupportGeometry CurrentOpenRestriction CurrentOpenRestrictionSupport CurrentDegreeTransport
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws CurrentAmbientOpenTrace CurrentIntegrationCriterion
  CurrentOpenIdentitySmooth CurrentCompactMapProper CurrentCompactInclusionRestriction CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatSmoothPushforward CurrentFlatLipschitzPushforwardBoundary
  CurrentBoundary CurrentBoundarySupport CurrentOpenRestrictionBoundary CurrentLocallyFlatBoundary
  MeasureUP MeasureBasic MeasureRestriction MeasureNullModification
  LipschitzUP FlatCurrentsUP FlatCurrentFinite SmoothCompactSet
  SliceTransverseTopBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Inclusion.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Variable U : set XT.
Hypothesis hU : forall x,U x -> norm_domain_interior NX U x.
Local Notation CU m := (@current_space R h2 N U hU m).
Local Notation CF m := (@current_space R h2 N Full hFull m).
Local Notation RS m := (@current_open_restriction R h2 N m U Full hU hFull (fun _ _=>Logic.I)).
Local Notation spU m := (@current_support R h2 N U hU m).
Local Notation spF m := (@current_support R h2 N Full hFull m).
Local Notation FU m := (@is_flat_current R h2 N m U hU).
Local Notation RF m := (@is_integration_representable_current R h2 N m Full hFull).
Local Notation RU m := (@is_integration_representable_current R h2 N m U hU).
Local Notation ZI U0 hU0 m T hT := (@CurrentOpenAmbientVariation.value R h2 N m U0 hU0 T hT).
Local Notation hId := (@current_open_identity_smooth R N U hU).

(** Source for [slice_transverse_identity_local]: supporting step for the
    support and boundary support conditions of Federer 4.3.11, pp. 448–449,
    transported by the open-domain inclusion. *)
Lemma slice_transverse_identity_local :
  @is_locally_metric_lipschitz R XT XT U (fun x:X=>x).
Proof.
move=> x hx.
have hOpen : @open XT U.
  rewrite openE=> y hy; exact: ((@norm_domain_interior_neighbourhood R X NX hNX U y).1 (@hU y hy)).
exists U; split; first exact: open_nbhs_nbhs (conj hOpen hx).
exists 1; split; first exact: ltr01.
split; first exact: ler01.
by move=> y z _ _; rewrite mul1r.
Qed.
Local Notation Incl m := (@CurrentFlatLipschitzPushforward.value R h2 N N m U Full hU hFull
  (fun x:X=>x) (fun _ _=>Logic.I) slice_transverse_identity_local).
Local Notation bdU j := (@current_boundary R h2 N j U hU).
Local Notation bdF j := (@current_boundary R h2 N j Full hFull).

(** Source for [slice_transverse_open_boundary_support]: supporting step for
    the support and boundary support conditions of Federer 4.3.11, pp.
    448–449, transported by the open-domain inclusion. *)
Definition slice_transverse_open_boundary_support m : CU m->set X :=
  match m as q return CU q->set X with
  | 0%N => fun _=>set0
  | j.+1 => fun P=>spU j (bdU j P)
  end.

(** Source for [slice_transverse_open_boundary_support_subset]: supporting
    step for the support and boundary support conditions of Federer 4.3.11,
    pp. 448–449, transported by the open-domain inclusion. *)
Lemma slice_transverse_open_boundary_support_subset m (T:CU m) :
  slice_transverse_open_boundary_support T `<=` spU m T.
Proof.
case: m T=> [|j] T x hx; first by case: hx.
exact: (@current_boundary_support_subset R h2 N j U hU T x hx).
Qed.

(** Source for [slice_transverse_compact_inclusion_exact]:
    the compact inclusion in the transverse formula of
    Federer 4.3.11, p. 449, keeps the actual support and
    recovers the original current by restriction. *)
Theorem slice_transverse_compact_inclusion_exact m (T:CU m) (hT:FU m T) :
  RS m (Incl m T hT)=T /\ spF m (Incl m T hT)=spU m T.
Proof.
have [K hK] := hT.
have hComp := @flat_supported_current_compact R h2 N m U hU K T hK.
have hProper := @current_compact_map_proper R h2 N N m U Full hU
  T (fun x:X=>x) (fun _ _=>Logic.I) (norm_class_continuous (hId 0%N)) hComp.
have e := @current_flat_lipschitz_pushforward_smooth R h2 N N m U Full hU hFull
  (fun x:X=>x) (fun _ _=>Logic.I) slice_transverse_identity_local T hT hId hProper.
have eR := @current_compact_inclusion_restriction R h2 N U Full hU hFull (fun _ _=>Logic.I) m T
  hComp hId hProper.
rewrite -e in eR.
split; first exact: eR.
apply/seteqP; split.
- have h := @current_flat_lipschitz_pushforward_support R h2 N N m U Full hU hFull
    (fun x:X=>x) (fun _ _=>Logic.I) slice_transverse_identity_local T hT.
  by rewrite image_id in h.
move=> x hx.
have hxR := @eq_ind_r (CU m) T (fun P=>spU m P x) hx (RS m (Incl m T hT)) eR.
exact: (@current_open_restriction_support_subset R h2 N m U Full hU hFull
  (fun _ _=>Logic.I) (Incl m T hT) x hxR).
Qed.

(** Source for [slice_transverse_inclusion_boundary_support]:
    the boundary of the included current has the same
    support, by 4.1.14, p. 371, as used in Federer
    4.3.11, p. 449. *)
Theorem slice_transverse_inclusion_boundary_support m (T:CU m) (hT:FU m T) :
  @slice_transverse_boundary_support R h2 N m (Incl m T hT)=
  slice_transverse_open_boundary_support T.
Proof.
case: m T hT=> [|j] T hT; first by [].
pose hB := @flat_current_boundary R h2 N j U hU T hT.
have eB := @current_flat_lipschitz_pushforward_boundary R h2 N N j U Full hU hFull
  (fun x:X=>x) (fun _ _=>Logic.I) slice_transverse_identity_local T hT hB.
change (spF j (bdF j (Incl j.+1 T hT))=spU j (bdU j T)).
rewrite eB.
exact: (@slice_transverse_compact_inclusion_exact j (bdU j T) hB).2.
Qed.

(** Source for [slice_transverse_open_degree_restriction]:
    the equal-degree identification leaves the restriction
    in Federer 4.3.11, p. 449, unchanged. *)
Lemma slice_transverse_open_degree_restriction m q (e:m=q) (T:CF m) :
  RS q (@current_degree_transport R h2 N Full hFull m q e T)=
  @current_degree_transport R h2 N U hU m q e (RS m T).
Proof. by case: q / e. Qed.

(** Source for [slice_transverse_compact_inclusion_variation]:
    the ambient variation and its metric density in
    Federer 4.3.11, p. 449, are the original ones.
    The ambient trace identity is 4.2.29, p. 435. *)
Theorem slice_transverse_compact_inclusion_variation m (T:CU m) (hT:FU m T) (hR:RU m T)
    (hQ:RF m (Incl m T hT)) :
  ZI Full hFull m (Incl m T hT) hQ=ZI U hU m T hR.
Proof.
pose Q := Incl m T hT.
have [eR eS] := @slice_transverse_compact_inclusion_exact m T hT.
have hS : RU m (RS m Q) := eq_ind_r (RU m) hR eR.
have e := @current_ambient_open_restriction_trace R h2 N m Full U hFull hU
  (fun _ _=>Logic.I) Q hQ hS.
have hp (A:CU m) (eA:A=T) (hA:RU m A) : ZI U hU m A hA=ZI U hU m T hR.
  by subst A; rewrite (Prop_irrelevance hA hR).
have e0 := @hp (RS m Q) eR hS.
rewrite -e0 e.
have hm := @current_open_ambient_variation_measure R h2 N m Full hFull Q hQ.
have hU0 := @current_open_ambient_variation_carried R h2 N m Full hFull Q hQ.
apply: funext=> B.
rewrite /measure_restrict.
apply: (@measure_null_modification_value R XT (ZI Full hFull m Q hQ) hm _ _ (~` spF m Q) hU0).
move=> x hx.
have hxS : spF m Q x by apply: contrapT=> h; exact: hx h.
have hxU : U x := (@eq_ind (set X) _ (fun S=>S x) hxS _ eS).1.
by split=> [hxB|[]]; first split.
Qed.
End Inclusion.
