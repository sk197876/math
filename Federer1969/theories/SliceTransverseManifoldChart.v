(** Federer (1969), 4.3.11, p. 449: straighten the submersion on A
    while retaining the actual ambient differential and the tangent
    space of A. Use 3.1.22, pp. 235–236, to start with a manifold
    chart, then 3.1.18, pp. 229–230, in its source. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialDirectional NormDifferentialChain NormDifferentialLinear
  NormDifferentialLocal NormClassOneUP NormRegularity NormRegularityOperations NormClassOneRestriction
  NormClassOneComposition NormOpenDomainLaws NormDiffeomorphismUP
  NormDiffeomorphismActualDifferentialInverse NormFiniteLinearBound
  EuclideanBlockLinearMaps EuclideanProductBox TangentConeUP EuclideanSubmanifoldUP
  NormCoordinateSystemUP SubmanifoldCoordinateSystems SubmanifoldCoordinateDifferential
  CurrentMapDifferential SliceTransverseSubmersionChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ManifoldChart.
Variable R : realType.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation X := (E N).
Local Notation Y := (E n).
Local Notation Z := (E m).
Local Notation p := (@euclidean_first_block_map R n k).
Variables (U A : set X) (f : X->Y) (D : X->Hom X Y).
Hypotheses (hA : @is_euclidean_submanifold R N m 1%N A)
  (hF : is_norm_class_one_field (NX N) (NX n) U f D).

(** Source for [slice_transverse_manifold_chart]: the source coordinate
    systems used in Federer 4.3.11, p. 449. The forward map is defined
    on an ambient open set for localization of the current, and the
    inverse map is defined on a full coordinate box. *)
Theorem slice_transverse_manifold_chart x : U x -> A x ->
  (forall y : Y, exists v, norm_tangent_cone (NX N) A x v /\ D x v=y) ->
  exists (W : set X) (u : Z) (e : R) (Phi : X->Z) (Psi : Z->X) (J : Z->Hom Z X),
    let B := @euclidean_product_box R n k u e in
    0<e /\ W x /\ W `<=` U /\
    norm_class_one (NX N) (NX m) W Phi /\
    is_norm_class_one_field (NX m) (NX N) B Psi J /\
    Phi x=u /\ Psi u=x /\
    (forall v, B v -> A (Psi v) /\ W (Psi v) /\ Phi (Psi v)=v) /\
    (forall y, A y -> W y -> B (Phi y) /\ Psi (Phi y)=y) /\
    forall v, B v -> [ /\ injective (J v),
        norm_tangent_cone (NX N) A (Psi v)=range (J v), f (Psi v)=p v &
        hom_comp (D (Psi v)) (J v)=p ].
Proof.
move=> hxU hxA hRank.
have [T [V [phi [psi [hxT hCoord]]]]] := @submanifold_coordinate_system_exists R N m 1%N A hA x hxA.
have [J0 [hJ0 [hInj hTan]]] := @submanifold_coordinate_inverse_differential R N m A T V phi psi hCoord.
pose O := [set v : Z | V v /\ U (psi v)].
pose g0 v := f (psi v).
pose D0 v := hom_comp (D (psi v)) (J0 v).
have hD0 := @norm_class_one_composite_field R Z X Y (NX m) (NX N) (NX n)
  (hNX m) (hNX N) (hNX n) V U psi f J0 D hJ0 hF.
have ex : psi (phi x)=x := norm_coordinate_base_inverse hCoord hxA hxT.
have hxO : O (phi x).
  change (V (phi x) /\ U (psi (phi x))); rewrite ex; split=> //.
  exact: (@norm_coordinate_forward_range R X Z (NX N) (NX m) (hNX N) (hNX m)
    A T V phi psi 1%N hCoord x hxT).
have hOnto y : exists w, D0 (phi x) w=y.
  have [v [hv ev]] := hRank y.
  rewrite -ex (@hTan (phi x) hxO.1) in hv.
  have [w _ hw] := hv.
  by exists w; rewrite /D0 hom_compE hw ex.
have [g [G [O0 [e [he [haO [hSub [hDiffeo hp]]]]]]]] :=
  @slice_transverse_submersion_chart R n k O g0 D0 (phi x) hxO hD0 hOnto.
pose u := g (phi x).
pose B := @euclidean_product_box R n k u e.
pose Phi y := g (phi y).
pose Psi v := psi (G v).
pose W := [set y : X | T y /\ O0 (phi y) /\ U y].
have hFw : forall v, B v -> O0 (G v) :=
  @norm_diffeomorphism_inverse_maps R Z Z (NX m) (NX m) (hNX m) (hNX m) O0 B g G 1%N hDiffeo.
have hBack : forall v, B v -> g (G v)=v :=
  @norm_diffeomorphism_right_inverse R Z Z (NX m) (NX m) (hNX m) (hNX m) O0 B g G 1%N hDiffeo.
have hFor : forall v, O0 v -> G (g v)=v :=
  @norm_diffeomorphism_left_inverse R Z Z (NX m) (NX m) (hNX m) (hNX m) O0 B g G 1%N hDiffeo.
have hG0 := @norm_diffeomorphism_inverse_class R Z Z (NX m) (NX m) (hNX m) (hNX m)
  O0 B g G 1%N hDiffeo.
have hg0 := @norm_diffeomorphism_forward_class R Z Z (NX m) (NX m) (hNX m) (hNX m)
  O0 B g G 1%N hDiffeo.
have [DG hG] := (@norm_class_firstP R Z Z (NX m) (NX m) (hNX m) (hNX m) B G).1 hG0.
pose J v := hom_comp (J0 (G v)) (DG v).
have hBV : B `<=` [set v : Z | B v /\ V (G v)] by move=> v hv; split=> //; exact: (hSub _ (hFw v hv)).1.
have hBo v : B v -> norm_domain_interior (NX m) B v by move=> hv; exact: (norm_class_one_zero hG hv).1.
have hJ := @norm_class_one_field_open_restriction R Z X (NX m) (NX N)
  _ B Psi J hBV hBo
  (@norm_class_one_composite_field R Z Z X (NX m) (NX m) (NX N)
     (hNX m) (hNX m) (hNX N) B V G psi DG J0 hG hJ0).
have hPhi0 := @norm_class_composition R X Z Z (NX N) (NX m) (NX m)
  (hNX N) (hNX m) (hNX m) T O0 phi g 1%N (norm_coordinate_class_forward hCoord) hg0.
have [E hE] := (@norm_class_firstP R X Z (NX N) (NX m) (hNX N) (hNX m)
  [set y : X | T y /\ O0 (phi y)] Phi).1 hPhi0.
have hW x0 : W x0 -> norm_domain_interior (NX N) W x0.
  move=> [hTx [hOx hUx]].
  have [r [hr hR]] := (norm_class_one_zero hE (conj hTx hOx)).1.
  have [s [hs hS]] := (norm_class_one_zero hF hUx).1.
  exists (Num.min r s); split; first by rewrite lt_min hr hs.
  move=> b; rewrite lt_min=> /andP [hbr hbs].
  exact: (conj (hR b hbr).1 (conj (hR b hbr).2 (hS b hbs))).
have hPhiW := @norm_class_one_field_open_restriction R X Z (NX N) (NX m)
  _ W Phi E (fun y hy=>conj hy.1 hy.2.1) hW hE.
have hInto v : B v -> A (Psi v) /\ W (Psi v) /\ Phi (Psi v)=v.
  move=> hv; have hO := hSub _ (hFw v hv).
  have hP := norm_coordinate_backward_membership hCoord hO.1.
  have eG := norm_coordinate_cancel hCoord hO.1.
  split; first exact: hP.1.
  split.
  - split; first exact: hP.2.
    split; first by rewrite /Psi eG; exact: hFw.
    exact: hO.2.
  by rewrite /Phi /Psi eG hBack.
have eqF v : B v -> f (Psi v)=p v.
  move=> hv; rewrite -[v in RHS](hBack v hv); exact: esym (hp (G v)).
exists W,u,e,Phi,Psi,J; split=> //.
split; first by split=> //; split.
split; first by move=> y hy; exact: hy.2.2.
split; first by exists E.
split=> //; split=> //.
split; first by rewrite /Psi /u hFor.
split=> //; split.
- move=> y hyA hy; split; first exact: (norm_diffeomorphism_maps hDiffeo hy.2.1).
  by rewrite /Psi /Phi (hFor (phi y) hy.2.1) (norm_coordinate_base_inverse hCoord hyA hy.1).
move=> v hv.
have hO := hFw v hv.
have eDG := @current_map_differential_unique R m m B G v (DG v) (norm_class_one_differential hG hv).
have hSym := norm_diffeomorphism_symmetric hDiffeo.
have hGinj : injective (DG v).
  rewrite -eDG; apply: can_inj.
  exact: (@norm_diffeomorphism_actual_differential_left_inverse R m B O0 G g hSym v hv).
have hGsurj a : exists c, DG v c=a.
  exists (@current_map_differential R m m O0 g (G v) a); rewrite -eDG.
  exact: (@norm_diffeomorphism_actual_differential_right_inverse R m B O0 G g hSym v hv a).
have hV := (hSub _ hO).1.
constructor.
- move=> u0 u1; rewrite /J !hom_compE=> hEq; apply: hGinj.
  exact: (@hInj (G v) hV (DG v u0) (DG v u1) hEq).
- rewrite /Psi (@hTan (G v) hV); apply/seteqP; split.
  + move=> w [a _ <-]; have [c ec] := hGsurj a.
    by exists c=> //; rewrite /J hom_compE ec.
  + by move=> w [a _ <-]; exists (DG v a)=> //; rewrite /J hom_compE.
- exact: eqF hv.
have hDiff := @norm_class_one_composite_field R Z X Y (NX m) (NX N) (NX n)
  (hNX m) (hNX N) (hNX n) B U Psi f J D hJ hF.
have hBD : B `<=` [set v : Z | B v /\ U (Psi v)] by move=> v0 hv0; split=> //; exact: (hInto v0 hv0).2.1.2.2.
have hd := @norm_differential_restrict R Z Y (NX m) (NX n) _ B _ v _ hBD (hBo v hv)
  (norm_class_one_differential hDiff (hBD _ hv)).
have hh := @norm_differential_domain_agreement R Z Y (NX m) (NX n) (hNX m) B
  (fun w=>f (Psi w)) p v _ eqF hd.
have hp0 := @norm_finite_linear_bounded R Z Y (NX m) (NX n) (hNX m) (hNX n) m
  (@coordinate_basis R m) (@coordinate_basisP R m) p.
exact: (norm_differential_unique (hNX m) (hNX n) hh
  (@norm_differential_linear R Z Y (NX m) (NX n) (hNX m) (hNX n) B v p (hBo v hv) hp0)).
Qed.
End ManifoldChart.
