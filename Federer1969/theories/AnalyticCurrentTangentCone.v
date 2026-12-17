(** Federer (1969), 4.3.18, pp. 458–459. Each analytic
    chain has an oriented analytic tangent cone at every
    centre, with convergence in the actual local flat
    topology of 4.3.16, pp. 455–456. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentTranslations CurrentTangentRescaling CurrentTangentLocalFlat
  CurrentOrientedCone CurrentOrientedCylinder CurrentTangentRescaleOrigin
  AnalyticChainUP AnalyticChainGroup AnalyticChainCompactBlockUP AnalyticChainOrientationField
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationActionScale AnalyticCompactBlockTranslation AnalyticCentredBlowup
  AnalyticCurrentTangentReduction AnalyticCurrentZeroCone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentTangentCone.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Ana := (@is_analytic_chain R h2 n Full hFull m).
Local Notation Cone := (@is_oriented_current_cone R h2 n m).
Local Notation Block := (@is_analytic_compact_block R h2 n m Full hFull).
Local Notation Scale b r hr T := (@current_tangent_rescale R h2 n m b r hr T).
Local Notation Limit b T Q := (@is_current_local_flat_limit_at_infinity R h2 n m
  (fun r hr => Scale b r hr T) Q).

Lemma centred_signed_block_limit (T : C) :
  (0<m)%N -> Block T -> exists Q : C, Ana Q /\ Cone Q /\ Limit 0 T Q.
Proof.
move=> hm [U [S [a [f [g [hP h]]]]]].
move: h=> [ha [_ [hK [hKU [D0 [c [hD [hc hT]]]]]]]].
pose B := @connected_component XT S a.
pose eta := @analytic_block_field R h2 n m hP.1 D0 B.
case: hc hT=> e; rewrite e.
- have eField : (fun b => 1 *: eta b) = eta by apply: funext=> b; rewrite scale1r.
  move=> hT.
  have hT0 : @is_submanifold_orientation_current R h2 n m Full hFull B eta T.
    by rewrite -eField.
  exact: (@analytic_centred_blowup R h2 n m hm U S a f g hP ha hK hKU D0 hD T hT0).
- move=> hT.
  have hNeg := @submanifold_orientation_current_action_scale R h2 n m Full hFull
    B (fun b => (-1:R) *: eta b) T (-1) hT.
  have eField : (fun b => (-1:R) *: ((-1:R) *: eta b)) = eta.
    by apply: funext=> b; rewrite scalerA mulrNN mulr1 scale1r.
  rewrite eField scaleN1r in hNeg.
  have [Q [hQ [hC hL]]] := @analytic_centred_blowup R h2 n m hm U S a f g hP ha
    hK hKU D0 hD (-T) hNeg.
  exists (-Q); split; first exact: analytic_chain_negate hQ.
  split; first exact: analytic_cone_negate hC.
  have hL' := @analytic_limit_negate R h2 n m 0 (-T) Q hL.
  by rewrite opprK in hL'.
Qed.
End AnalyticCurrentTangentCone.

Section AnalyticCurrentTangentConeEndpoint.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C m := (@current_space R h2 n Full hFull m).

(** Source for [is_analytic_oriented_cone] and
    [is_analytic_oriented_cylinder]: Federer 4.3.18, p. 458. *)
Definition is_analytic_oriented_cone m (Q : C m) : Prop :=
  @is_analytic_chain R h2 n Full hFull m Q /\
  @is_oriented_current_cone R h2 n m Q.

Definition is_analytic_oriented_cylinder m (u : X) (Q : C m) : Prop :=
  @is_analytic_chain R h2 n Full hFull m Q /\
  @is_oriented_current_cylinder R h2 n m u Q.

(** Source for [federer_4_3_18]: the oriented analytic tangent cone
    and the full limit in Federer 4.3.18, pp. 458–459. *)
Theorem federer_4_3_18 m (T : C m) (b : X) :
  @is_analytic_chain R h2 n Full hFull m T ->
  exists Q : C m, is_analytic_oriented_cone Q /\
    @is_current_local_flat_limit_at_infinity R h2 n m
      (fun r hr => @current_tangent_rescale R h2 n m b r hr T) Q.
Proof.
move=> hT.
suffices [Q [hQ [hC hL]]] : exists Q : C m,
    @is_analytic_chain R h2 n Full hFull m Q /\
    @is_oriented_current_cone R h2 n m Q /\
    @is_current_local_flat_limit_at_infinity R h2 n m
      (fun r hr => @current_tangent_rescale R h2 n m b r hr T) Q.
  by exists Q; split=> //; split.
move: hT.
case: m T=> [|j] T hT.
  exact: (@analytic_current_zero_tangent_cone R h2 n T b hT).
apply: (@analytic_current_tangent_reduce_to_blocks R h2 n j.+1 b _ T hT).
move=> P hP.
pose U := @current_translation_pushforward R h2 n j.+1 (-b) P.
have hU := @analytic_compact_block_translate_to_origin R h2 n j.+1 b P (ltn0Sn j) hP.
have [Q [hQ [hC hL]]] := centred_signed_block_limit (ltn0Sn j) hU.
exists Q; split=> //; split=> //.
have eF : (fun r hr => @current_tangent_rescale R h2 n j.+1 b r hr P) =
    (fun r hr => @current_tangent_rescale R h2 n j.+1 0 r hr U).
  apply: functional_extensionality_dep=> r; apply: funext=> hr.
  exact: current_tangent_rescale_translate.
by rewrite eF.
Qed.
End AnalyticCurrentTangentConeEndpoint.
