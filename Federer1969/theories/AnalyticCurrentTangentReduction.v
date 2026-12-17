(** Federer (1969), 4.3.18, p. 458. The local block
    decomposition of 4.2.28, p. 434 reduces the analytic
    tangent cone theorem to oriented analytic compact blocks. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentSupportGeometry CurrentDilation TopologicalGroupUP
  GeneratedAdditiveSubgroupUP GeneratedAdditiveSubgroupSealed
  AnalyticChainUP AnalyticChainGroup AnalyticChainCompactBlockUP
  AnalyticChainCompactBlockGroup AnalyticChainLocalBlockGroup
  CurrentOrientedCone CurrentTangentRescaling CurrentTangentGermLimit CurrentTangentLocalFlat
  CurrentTangentRescaleOrigin CurrentTangentLimitGermTransfer LocalFlatCurrentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentTangentReduction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Ana := (@is_analytic_chain R h2 n Full hFull m).
Local Notation rescale b r hr P := (@current_tangent_rescale R h2 n m b r hr P).
Local Notation Cone := (@is_oriented_current_cone R h2 n m).
Local Notation Dil r hr Q := (@current_dilation R h2 n m r hr Q).
Local Notation Limit b T Q := (@is_current_local_flat_limit_at_infinity R h2 n m
  (fun r hr => rescale b r hr T) Q).
Local Notation Block := (@is_analytic_compact_block R h2 n m Full hFull).
Local Notation Group := (@analytic_compact_block_group R h2 n Full hFull m).

Local Lemma analytic_rescale_add b r (hr : 0 < r) (S T : C) :
  rescale b r hr (S+T) = rescale b r hr S+rescale b r hr T.
Proof.
have h := @current_tangent_rescale_linear R h2 n m b r hr 1 S T.
by rewrite !scale1r in h.
Qed.

Local Lemma analytic_rescale_negate b r (hr : 0 < r) (S : C) :
  rescale b r hr (-S) = - rescale b r hr S.
Proof.
have h := @current_tangent_rescale_linear R h2 n m b r hr (-1) S 0.
by rewrite !scaleN1r !addr0 current_tangent_rescale_zero addr0 in h.
Qed.

Local Lemma analytic_cone_zero : Cone (0 : C).
Proof.
move=> r hr; rewrite -(@current_tangent_rescale_at_zero R h2 m n r hr 0).
exact: current_tangent_rescale_zero.
Qed.

Local Lemma analytic_cone_add (P Q : C) :
  Cone P -> Cone Q -> Cone (P+Q).
Proof.
move=> hp hq r hr.
rewrite -(@current_tangent_rescale_at_zero R h2 m n r hr (P+Q)) analytic_rescale_add.
by rewrite !current_tangent_rescale_at_zero (hp r hr) (hq r hr).
Qed.

Lemma analytic_cone_negate (P : C) : Cone P -> Cone (-P).
Proof.
move=> hp r hr.
rewrite -(@current_tangent_rescale_at_zero R h2 m n r hr (-P)) analytic_rescale_negate.
by rewrite current_tangent_rescale_at_zero (hp r hr).
Qed.

Local Lemma analytic_limit_add b (S T P Q : C) :
  Limit b S P -> Limit b T Q -> Limit b (S+T) (P+Q).
Proof.
move=> hS hT W hW hK e he.
have [l [hl hL]] := (@current_local_flat_limit_add R h2 n m
  (fun r hr => rescale b r hr S) (fun r hr => rescale b r hr T) P Q hS hT) W hW hK e he.
exists l; split=> // r hr hR.
rewrite analytic_rescale_add.
exact: (hL r hr hR).
Qed.

Lemma analytic_limit_negate b (S P : C) : Limit b S P -> Limit b (-S) (-P).
Proof.
move=> hS W hW hK e he.
have [l [hl hL]] := hS W hW hK e he.
exists l; split=> // r hr hR.
rewrite analytic_rescale_negate.
have eN : -rescale b r hr S-(-P) = -(rescale b r hr S-P).
  by rewrite opprB opprK addrC.
rewrite eN.
exact: (@local_flat_current_near_negate R h2 n m Full hFull W e _ (hL r hr hR)).
Qed.

Local Lemma analytic_limit_outside b (T : C) : ~ spt T b -> Limit b T 0.
Proof.
move=> hb; apply: (@current_tangent_rescale_germ_limit R h2 n m T 0 0 b).
  by rewrite subr0.
move=> r hr; exact: current_tangent_rescale_zero.
Qed.

(** Source for [analytic_current_tangent_reduce_to_blocks]: the
    reduction in the second paragraph of Federer 4.3.18, p. 458.
    The neighbourhoods of 4.3.16, pp. 455–456 allow addition
    and negation of the limits. *)
Theorem analytic_current_tangent_reduce_to_blocks b :
  (forall P : C, Block P -> exists Q : C, Ana Q /\ Cone Q /\ Limit b P Q) ->
  forall T : C, Ana T -> exists Q : C, Ana Q /\ Cone Q /\ Limit b T Q.
Proof.
move=> hBlock T hT.
pose H : set C := [set P | exists Q : C, Ana Q /\ Cone Q /\ Limit b P Q].
have hAS := @federer_4_2_28_subgroup R h2 n Full hFull m.
have hH : is_subgroup (fun P Q : C => P+Q) (fun P => -P) 0 H.
  constructor.
  - exists 0; split; first exact (subgroup_unit hAS).
    split; first exact: analytic_cone_zero.
    apply: analytic_limit_outside.
    exact: (@analytic_chain_support_zero R h2 n Full hFull m b).
  - move=> P Q [P' [hP [hcP hLP]]] [Q' [hQ [hcQ hLQ]]].
    exists (P'+Q'); split; first exact: (subgroup_mul hAS hP hQ).
    split; [exact: analytic_cone_add hcP hcQ | exact: analytic_limit_add hLP hLQ].
  - move=> P [Q [hQ [hc hL]]].
    exists (-Q); split; first exact: (subgroup_inv hAS hQ).
    split; [exact: analytic_cone_negate hc | exact: analytic_limit_negate hL].
case: (pselect (spt T b))=> hb; last first.
  exists 0; split; first exact (subgroup_unit hAS).
  split; [exact: analytic_cone_zero | exact: analytic_limit_outside hb].
have [r [P [hr [_ [hP hGerm]]]]] := @analytic_chain_local_block_group R h2 n Full hFull m T b hT hb.
have hNear : ~ spt (T-P) b.
  move=> hb'; apply: (hGerm b hb').2.
  change (N (b-b) < r).
  by rewrite subrr (real_seminorm_zero (inner_norm_real_norm (@euclidean_inner_productP R n)).1).
have hGen := @GeneratedAdditiveSubgroup.laws C Block.
have [Q [hQ [hc hLP]]] := (generated_additive_subgroup_least hGen hH hBlock) P hP.
exists Q; split=> //; split=> //.
exact: (@current_tangent_limit_germ_transfer R h2 n m b T P Q hNear hLP).
Qed.
End AnalyticCurrentTangentReduction.
