(** MK2, Corollary 3.17. At a positive-radius boundary,
    continuity makes the graph jet independent of which
    local class-two extension supplies it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator NormRegularity
  NormRegularityOperations NormDifferentialUP NormDifferentialDirectional NormDifferentialLocal
  NormLinearDomainLaws NormClassOneUP.
From MK2 Require Import ReachClosedGraphJets ReachClosedBaseDensity ReachGraphDomain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachClosedGraphJetUniqueness.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation H := (Hom V W).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).

Local Lemma closed_base_continuous_agreement (Y : lmodType R) (N:Y->R) (G:is_real_norm N)
    (c x:V) (r : \bar R) (U:set V) (f g:V->Y) :
  (0<r)%E -> mk2_graph_closed_base c r x -> U x ->
  norm_class GV G U f 0%N -> norm_class GV G U g 0%N ->
  (forall z, mk2_graph_open_base c r z -> U z -> f z=g z) -> f x=g x.
Proof.
move=> hr hx hxU hf hg hEq.
have hC := norm_class_continuous (norm_class_subtract hf hg).
pose e := N (f x-g x).
case: (ltP 0 e)=> [hp|he].
  have [[r0 [hr0 hU]] hCont] := hC x hxU.
  have [d [hd hDiff]] := hCont e hp.
  have hs : 0<Num.min r0 d by rewrite lt_min hr0 hd.
  have [z [hz hNear]] := @mk2_closed_base_interior_approach R m c x r hr hx _ hs.
  have /andP [hrz hdz] : (NV (z-x)<r0) && (NV (z-x)<d) by move: hNear; rewrite lt_min.
  have hXZ : x+(z-x)=z by rewrite addrC subrK.
  have hzU := hU _ hrz.
  have he' := hDiff (z-x) hzU hdz.
  rewrite hXZ in hzU he'.
  rewrite (hEq z hz hzU) subrr sub0r (real_seminorm_negate G.1) -/e ltxx in he'.
  by [].
- have he0 : e=0.
    have hN := real_seminorm_nonnegative G.1 (f x-g x).
    by apply/eqP; rewrite eq_le he; exact hN.
  have heZ := G.2 _ he0.
  by apply/eqP; move/eqP: heZ; rewrite subr_eq0.
Qed.

Lemma mk2_closed_graph_jet_unique (c x : V) (r : \bar R) (f : V->W)
    (D E : H) (K L : Hom V H) :
  (0<r)%E -> mk2_graph_closed_base c r x ->
  mk2_closed_graph_jet (mk2_graph_closed_base c r) f x D K ->
  mk2_closed_graph_jet (mk2_graph_closed_base c r) f x E L -> D=E /\ K=L.
Proof.
move=> hr hx [U [F [F1 [F2 [hxU [hF [<- <-]]]]]]] [W0 [G [G1 [G2 [hxW [hG [<- <-]]]]]]].
pose B := mk2_graph_open_base c r.
pose J := U `&` W0.
pose O := B `&` J.
have hJ z (hz:J z) : norm_domain_interior NV J z.
  apply: norm_domain_intersection_interior.
  - exact: norm_differential_interior (hF.2.2.2.1 z hz.1).
  - exact: norm_differential_interior (hG.2.2.2.1 z hz.2).
have hO z (hz:O z) : norm_domain_interior NV O z.
  apply: norm_domain_intersection_interior; [exact: mk2_graph_open_base_interior hz.1|exact: hJ z hz.2].
have h1 z (hz:O z) : F1 z=G1 z.
  have hf := norm_differential_restrict (fun y (hy:O y)=>hy.2.1) (hO z hz) (hF.2.2.2.1 z hz.2.1).
  have hg := norm_differential_restrict (fun y (hy:O y)=>hy.2.2) (hO z hz) (hG.2.2.2.1 z hz.2.2).
  have hEf y (hy:O y) : F y=G y.
    by rewrite -(hF.2.2.1 y (ltW hy.1) hy.2.1) -(hG.2.2.1 y (ltW hy.1) hy.2.2).
  have hh := @norm_differential_domain_agreement R V W NV NW GV O F G z (F1 z) hEf hf.
  exact (@norm_differential_unique R V W NV NW GV GW O G z (F1 z) (G1 z) hh hg).
have h2 z (hz:O z) : F2 z=G2 z.
  have hf := norm_differential_restrict (fun y (hy:O y)=>hy.2.1) (hO z hz) (hF.2.2.2.2.1 z hz.2.1).
  have hg := norm_differential_restrict (fun y (hy:O y)=>hy.2.2) (hO z hz) (hG.2.2.2.2.1 z hz.2.2).
  have hh := @norm_differential_domain_agreement R V H NV NH GV O F1 G1 z (F2 z) h1 hf.
  exact (@norm_differential_unique R V H NV NH GV GH O G1 z (F2 z) (G2 z) hh hg).
have hxJ : J x by split.
have hLeft (f1:V->H) : norm_class GV GH U f1 0%N -> norm_class GV GH J f1 0%N.
  exact: (@norm_class_open_restriction R V H NV NH GV GH U J f1 0%N (fun y hy=>hy.1) hJ).
have hRight (g1:V->H) : norm_class GV GH W0 g1 0%N -> norm_class GV GH J g1 0%N.
  exact: (@norm_class_open_restriction R V H NV NH GV GH W0 J g1 0%N (fun y hy=>hy.2) hJ).
split.
- exact: (@closed_base_continuous_agreement H NH GH c x r J F1 G1 hr hx hxJ
    (hLeft _ (norm_class_lower (leq0n _) hF.2.1)) (hRight _ (norm_class_lower (leq0n _) hG.2.1))
    (fun z hz hZ=>h1 z (conj hz hZ))).
- apply: hom_ext=> v.
  apply: (@closed_base_continuous_agreement H NH GH c x r J
    (fun z=>F2 z v) (fun z=>G2 z v) hr hx hxJ (hLeft _ (hF.2.2.2.2.2 v)) (hRight _ (hG.2.2.2.2.2 v))).
  by move=> z hz hZ; rewrite (h2 z (conj hz hZ)).
Qed.
End ReachClosedGraphJetUniqueness.
