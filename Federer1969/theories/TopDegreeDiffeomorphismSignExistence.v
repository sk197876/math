(** Federer (1969), 4.1.31, pp. 389, 391:
    transport the standard orientation on all
    of R^n by the original global C1
    diffeomorphism. Connectedness gives a single
    sign before any possibly disconnected open
    set is selected. Existence uses only
    the preceding orientation-image and two-sign laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorMaps
  ExteriorNorm ExteriorFrameUnitNorm FiniteCoordinates FiniteExteriorPowers CurrentCoefficientNorms
  CurrentMapDifferential InnerConvex NormConvexConnected
  SubmanifoldOrientationUP SubmanifoldOrientationConnected
  SubmanifoldOrientationSetTransport StandardEuclideanOrientation
  SubmanifoldDiffeomorphismOrientationUP SubmanifoldDiffeomorphismOrientationSealed
  TopDegreeDiffeomorphismSignUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TopSignExistence.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X=>True).
Local Notation FT := [the topologicalType of set_type (Full : set XT)].
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n n)).
Hypothesis hPositive : (0<n)%N.
Variables f g : X->X.
Hypothesis hD : is_norm_diffeomorphism hNX hNX Full Full f g 1%N.

(** Source for [top_degree_diffeomorphism_sign_exists]:
    the global two-sign consequence of
    the preceding orientation assertions, used
    by the Gauss--Green coordinate change
    in 4.1.31, p. 391. *)
Theorem top_degree_diffeomorphism_sign_exists :
  exists s : R, @is_top_degree_diffeomorphism_sign R h2 n f s.
Proof.
pose zeta := fun _ : FT=>(top : VT).
have hZeta := @standard_euclidean_orienting_field R h2 n.
pose chi := @SubmanifoldDiffeomorphismOrientation.value R h2 n n
  Full Full Full f g hD (fun _ _=>Logic.I) hPositive zeta hZeta.
have hChi := @SubmanifoldDiffeomorphismOrientation.laws R h2 n n
  Full Full Full f g hD (fun _ _=>Logic.I) hPositive zeta hZeta.
have hImage : f @` Full=Full.
  exact: (@norm_diffeomorphism_image R X X NX NX hNX hNX
    Full Full f g 1%N hD).
have hOnto y : (f @` Full) y by rewrite hImage.
pose lift (y : FT) : set_type ((f @` Full) : set XT) :=
  exist _ (set_val y) (mem_set (hOnto (set_val y))).
pose eta := fun y : FT=>chi (lift y).
have hTransport : forall
    (c : set_type ((f @` Full) : set XT)) (y : FT),
    set_val c=set_val y -> chi c=eta y.
  move=> c y hSame.
  have hEqual : c=lift y by apply: val_inj; exact hSame.
  by rewrite hEqual.
have hEta := @submanifold_orienting_field_set_transport R h2 n n
  (f @` Full) Full chi eta hImage hTransport
  (submanifold_diffeomorphism_orientation_orients hChi).
have hConnected : @connected XT Full.
  exact: (@norm_inner_convex_connected R X NX hNX Full
    (fun _ _ _ _ _ _ _=>Logic.I)).
have hSigns := @submanifold_orientations_at_most_two R h2 n n Full
  zeta eta hZeta hEta hConnected.
have hValue x :
    let v := exterior_power_map (hom_as_linear
      (@current_map_differential R n n Full f x)) n top in
    eta (exist _ (f x) (mem_set Logic.I))=
      ((@exterior_norm R h2 X (@euclidean_inner_product R n)
        (@euclidean_inner_productP R n) n v)^-1)*:v.
  pose b : FT := exist _ x (mem_set Logic.I).
  pose c := lift (exist _ (f x) (mem_set Logic.I)).
  exact: (@submanifold_diffeomorphism_orientation_value R h2 n n
    Full Full f zeta chi hChi b c (erefl (f x))).
case: hSigns=> hSign.
- exists 1; split; first by left.
  move=> x; have h := hValue x.
  rewrite hSign /zeta in h.
  cbv zeta; rewrite scale1r; exact (esym h).
- exists (-1); split; first by right.
  move=> x; have h := hValue x.
  rewrite hSign /zeta in h.
  cbv zeta; rewrite scaleN1r; exact (esym h).
Qed.
End TopSignExistence.

(** Source for [top_degree_diffeomorphism_sign_unique]:
    the nonzero standard top vector fixes
    the global sign in 4.1.31,
    p. 391. No point of an
    auxiliary open set is selected. *)
Theorem top_degree_diffeomorphism_sign_unique
    (R : realType) (h2 : (1+1:R)!=0) n
    (f : R_n R n->R_n R n) (s t : R) :
  @is_top_degree_diffeomorphism_sign R h2 n f s ->
  @is_top_degree_diffeomorphism_sign R h2 n f t -> s=t.
Proof.
move=> hS hT.
pose X := R_n R n.
pose top := e_lambda (@coordinate_basis R n) (ord_tuple n).
have hUnit : @exterior_norm R h2 X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) n top= 1 :=
  @euclidean_top_product_unit_norm R h2 n.
have hTop : top!=0.
  by rewrite -(exterior_norm_eq0 h2 (@euclidean_inner_productP R n))
    hUnit oner_eq0.
have hEqual : s*:top=t*:top := eq_trans (esym (hS.2 (0:X))) (hT.2 (0:X)).
have hZero : (s-t)*:top=0 by rewrite scalerBl hEqual subrr.
have hScalar : s-t=0.
  apply/eqP.
  move/eqP: hZero; by rewrite scaler_eq0 (negbTE hTop) orbF.
exact: subr0_eq hScalar.
Qed.
