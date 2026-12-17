(** Federer (1969), 4.3.11, p. 449: choose the compact
    coordinate neighbourhood in the submersion chart of
    3.1.18, pp. 229–230, and 3.1.22, pp. 235–236. The
    ambient class-one extensions agree on neighbourhoods
    of the relevant compact sets, as in 4.1.14, p. 372. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormClassZeroTopology NormDifferentialLocal NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  FiniteCoordinates EuclideanProductBox EuclideanBlockLinearMaps EuclideanSubmanifoldUP TangentConeUP
  SmoothCompactSet MetricClosedBalls MetricOpenShrinking EuclideanNormClosedBalls
  ClassOneCompactGlobalLipschitzRepresentative CurrentMapDifferential
  LipschitzUP LipschitzBasic SliceTransverseManifoldChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactChart.
Variable R : realType.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation p := (@euclidean_first_block_map R n k).
Variables (U A : set (E N)) (f : E N->E n) (D : E N->Hom (E N) (E n)).
Hypotheses (hA : @is_euclidean_submanifold R N m 1%N A)
  (hf : is_norm_class_one_field (NX N) (NX n) U f D).

(** Source for [slice_transverse_compact_chart]: the original
    map is the first coordinate in Federer 4.3.11, p. 449,
    also after making chart extensions for compact images. *)
Theorem slice_transverse_compact_chart x : U x -> A x ->
  (forall y : E n, exists v, norm_tangent_cone (NX N) A x v /\ D x v=y) ->
  exists (O : set (XT N)) (K : set (XT N)) (V : set (XT m))
      (Phi : E N->E m) (Psi : E m->E N) (J : E m->Hom (E m) (E N)),
    open O /\ O x /\ O `<=` K /\ compact K /\ K `<=` U /\ open V /\
    @is_metric_lipschitz R (XT N) (XT m) setT Phi /\
    @is_metric_lipschitz R (XT m) (XT N) setT Psi /\
    norm_class_one (NX N) (NX m) setT Phi /\
    is_norm_class_one_field (NX m) (NX N) setT Psi J /\
    Phi @` K `<=` V /\
    (forall y, A y -> K y -> Psi (Phi y)=y) /\
    (forall u v, V u -> V v -> Psi u=Psi v -> u=v) /\
    (forall v,V v -> K (Psi v) -> Phi (Psi v)=v) /\
    forall v,V v -> [ /\ A (Psi v), U (Psi v), injective (J v), f (Psi v)=p v &
      hom_comp (D (Psi v)) (J v)=p /\ norm_tangent_cone (NX N) A (Psi v)=range (J v) ].
Proof.
move=> hxU hxA hRank.
have [W [u [s [phi [psi [J0 [hs [hxW [hWU [hPhi [hJ0 [ex [_ [hIn [hOut hD]]]]]]]]]]]]]]] :=
  @slice_transverse_manifold_chart R N n k U A f D hA hf x hxU hxA hRank.
pose B := @euclidean_product_box R n k u s.
have hPhi0 : norm_class_zero (NX N) (NX m) W phi.
  by have [P hP] := hPhi; exact: norm_class_one_zero hP.
have hW := @norm_class_zero_domain_open R (E N) (E m) (NX N) (NX m) (hNX N) W phi hPhi0.
have hB := @norm_class_zero_domain_open R (E m) (E N) (NX m) (NX N) (hNX m) B psi (norm_class_one_zero hJ0).
pose W1 := W `&` phi @^-1` B.
have hW1 : @open (XT N) W1.
  rewrite openE=> w [hw hInB].
  have hN := @norm_class_zero_continuous_at R (E N) (E m) (NX N) (NX m)
    (hNX N) (hNX m) W phi w hPhi0 hw B (open_nbhs_nbhs (conj hB hInB)).
  exact: (@filterI _ _ (nbhs_filter w) _ _ (open_nbhs_nbhs (conj hW hw)) hN).
have hx1 : W1 x.
  split; first exact: hxW.
  change (B (phi x)); rewrite ex.
  exact: (@euclidean_product_box_center R n k u s hs).
have [r [hr hR]] := @metric_open_contains_closed_ball R (XT N) W1 x hW1 hx1.
pose K := @metric_closed_ball R (XT N) x r.
pose O := [set y : XT N | mdist (x:XT N) y<r].
have hK : compact K := @euclidean_norm_closed_ball_compact R N x r.
have hKW : K `<=` W by move=> y hy; exact: (@hR y hy).1.
have hKu : K `<=` U := subset_trans hKW hWU.
have hWO y : W y -> norm_domain_interior (NX N) W y := fun hy=>(hPhi0 y hy).1.
pose KC := @Build_smooth_compact_set R (E N) (NX N) (hNX N) W K hKW hK.
have [Phi [WP [hWP [hKWP [hWPW [hPhiI [hGP [eP _]]]]]]]] :=
  @class_one_compact_global_lipschitz_representative R N m W hWO KC phi hPhi.
have hPhiT : @is_metric_lipschitz R (XT N) (XT m) setT Phi.
  have [L [hL [hL0 hLbound]]] := hPhiI.
  exists L; split; first exact: hL.
  split; first exact: hL0.
  move=> a b _ _; have h := hLbound a b Logic.I Logic.I.
  rewrite !inner_metric_distanceE in h.
  by rewrite !real_norm_metric_distanceE.
have hPComp : compact ((fun y : XT N=>(Phi y:XT m)) @` K).
  have [DP hDP] := hGP.
  have hC : continuous (fun y : XT N=>(Phi y:XT m)).
    move=> y; exact: (@norm_class_zero_continuous_at R (E N) (E m) (NX N) (NX m)
      (hNX N) (hNX m) setT Phi y (norm_class_one_zero hDP) Logic.I).
  exact: (continuous_compact (continuous_subspaceT hC) hK).
have hPB : Phi @` K `<=` B.
  move=> y [a ha <-]; rewrite (@eP a (hKWP a ha)).
  exact: (@hR a ha).2.
have hBO y : B y -> norm_domain_interior (NX m) B y.
  have hZero := norm_class_one_zero hJ0.
  by move=> hy; exact: (@hZero y hy).1.
pose PC := @Build_smooth_compact_set R (E m) (NX m) (hNX m) B (Phi @` K) hPB hPComp.
have [Psi [V [hV [hPV [hVB [hPsiI [hPsi0 [ePsi eD]]]]]]]] :=
  @class_one_compact_global_lipschitz_representative R m N B hBO PC psi (ex_intro _ J0 hJ0).
have [J hJ] := hPsi0.
have hPsiT : @is_metric_lipschitz R (XT m) (XT N) setT Psi.
  have [L [hL [hL0 hLbound]]] := hPsiI.
  exists L; split; first exact: hL.
  split; first exact: hL0.
  move=> a b _ _; have h := hLbound a b Logic.I Logic.I.
  rewrite !inner_metric_distanceE in h.
  by rewrite !real_norm_metric_distanceE.
have eJ v : V v -> J v=J0 v.
  move=> hv.
  have hG := @current_map_differential_unique R m N setT Psi v (J v) (norm_class_one_differential hJ Logic.I).
  have hF := @current_map_differential_unique R m N B psi v (J0 v) (norm_class_one_differential hJ0 (hVB v hv)).
  exact: (etrans (esym hG) (etrans (@eD v hv) hF)).
exists O,K,V,Phi,Psi,J.
split; first exact: (@metric_open_ball_open R (XT N) x r).
split; first by change (is_true (mdist (x:XT N) x<r)); rewrite mdistxx.
split; first by move=> y hy; exact: ltW hy.
split; first exact: hK.
split; first exact: hKu.
split; first exact: hV.
split; first exact: hPhiT.
split; first exact: hPsiT.
split; first exact: hGP.
split; first exact: hJ.
split; first exact: hPV.
split.
- move=> y hy hKy.
  have hyP : V (Phi y) by apply: hPV; exists y.
  by rewrite (@ePsi (Phi y) hyP) (@eP y (hKWP y hKy)) (@hOut y hy (hKW y hKy)).2.
split.
- move=> a b ha hb; rewrite (@ePsi a ha) (@ePsi b hb)=> e.
  have he := congr1 phi e.
  by rewrite (@hIn a (hVB a ha)).2.2 (@hIn b (hVB b hb)).2.2 in he.
split.
- move=> v hv hvK.
  by rewrite (@eP (Psi v) (hKWP _ hvK)) (@ePsi v hv) (@hIn v (hVB v hv)).2.2.
move=> y hy.
rewrite (@ePsi y hy) (@eJ y hy).
have [hAy [hyW _]] := @hIn y (hVB y hy).
have [hJiny hRange hProj hCompose] := @hD y (hVB y hy).
split; [exact: hAy|exact: (@hWU _ hyW)|exact: hJiny|exact: hProj|by split].
Qed.
End CompactChart.
