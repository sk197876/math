(** Federer (1969), 4.3.18, p. 458, in degree zero. The actual
    germ is an integer point current by 4.2.28, p. 434. Every
    centred rescaling takes that point to the origin. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentSupportGeometry CurrentDilation CurrentDirac
  AnalyticChainUP AnalyticChainGroup AnalyticChainCompactBlockGroup
  AnalyticChainLocalBlockGroup AnalyticChainLocalZeroCoefficient
  CurrentTangentRescaling CurrentTangentGermLimit CurrentTangentLocalFlat CurrentTangentDirac
  CurrentOrientedCone CurrentTangentRescaleOrigin.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentZeroCone.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull 0%N).
Local Notation spt := (@current_support R h2 n Full hFull 0%N).
Local Notation Ana := (@is_analytic_chain R h2 n Full hFull 0%N).
Local Notation delta := (@dirac_current R h2 n Full hFull).
Local Notation rescale b r hr P := (@current_tangent_rescale R h2 n 0%N b r hr P).
Local Notation Cone := (@is_oriented_current_cone R h2 n 0%N).

(** Source for [analytic_current_zero_tangent_cone]: the
    degree-zero case of Federer 4.3.18, p. 458, retaining the
    possible zero multiplicity at a centre outside the support. *)
Theorem analytic_current_zero_tangent_cone (T : C) (b : X) : Ana T ->
  exists Q : C, Ana Q /\ Cone Q /\
    @is_current_local_flat_limit_at_infinity R h2 n 0%N (fun r hr => rescale b r hr T) Q.
Proof.
move=> hT.
have [k hK] : exists k : int, ~ spt (T-k%:~R*:delta b) b.
  case: (pselect (spt T b))=> hb; last by exists 0%Z; rewrite scale0r subr0.
  have [O [k [_ [hbO [_ hSupp]]]]] :=
    @federer_4_2_28_local_decomposition_zero R h2 n Full hFull T b hT hb.
  exists k=> h; exact: (hSupp b h).2 hbO.
pose Q := k%:~R*:delta 0.
have hG := @analytic_chain_dirac_in_block_group R h2 n Full hFull 0 Logic.I.
have hQ := @analytic_compact_block_group_integer_scale R h2 n Full hFull 0%N (delta 0) k hG.
exists Q; split.
  exact: (@analytic_compact_block_group_analytic_rectifiable R h2 n Full hFull 0%N Q hQ).1.
split.
  move=> r hr; rewrite -(@current_tangent_rescale_at_zero R h2 0%N n r hr Q).
  exact: (@current_tangent_rescale_dirac R h2 n 0 r hr (k%:~R : R)).
apply: (@current_tangent_rescale_germ_limit R h2 n 0%N T (k%:~R*:delta b) Q b hK).
move=> r hr; exact: (@current_tangent_rescale_dirac R h2 n b r hr (k%:~R : R)).
Qed.
End AnalyticCurrentZeroCone.
