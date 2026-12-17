(** Federer (1969), 4.3.14, p. 454. The first differential of
    [(t,x) ↦ tx] sends the time direction to [x] and its spatial
    exterior factor has the positive dilation differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  InnerNorm HilbertFormCompactness ExteriorGrading ExteriorMaps ExteriorHomogeneousProducts
  FiniteCoordinates ExteriorPowers FiniteExteriorPowers EuclideanOneCoordinate EuclideanBlockCoordinates
  EuclideanCartesianMap CurrentAmbientCartesianProduct CurrentMapDifferential CurrentDilation
  CurrentHomotopyUP CurrentHomotopyExteriorDifferential CurrentAffineHomotopyDifferential
  CurrentConeHomotopySealed CurrentConeHomotopyClass CurrentCartesianVectorProduct
  ScalarSegmentCoordinateValues CurrentConeRadialProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialProductDifferential.
Variable R : realType.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (1+n)%N).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation H := (@current_cone_radial_map R n).
Local Notation A := (@setT R).
Local Notation hH := (@current_cone_ambient_homotopy R n 0 U hU).
Local Notation Pt t x := (@euclidean_block_join R 1 n (euclidean_one_embed t,x)).
Local Notation DH t x := (@current_map_differential R (1+n)%N n setT H (Pt t x)).
Local Notation Top := (e_lambda (@coordinate_basis R 1) (ord_tuple 1)).
Local Notation P := (@current_cartesian_vector_product R 1 n 1 k).

(** Federer (1969), 4.3.14, p. 454, through the differential
    and product calculation of 4.1.9, p. 363. The input coefficient
    is the time top vector followed by the spatial coefficient. *)
Lemma current_cone_radial_map_exterior_image t x (eta : exterior_power X k) :
  exterior_power_map (hom_as_linear (DH t x)) (1+k)%N (P Top eta) =
  exterior_product (exterior_first_inclusion X x)
    (exterior_power_map (hom_as_linear (@current_dilation_hom R n t)) k eta).
Proof.
pose AU := @current_homotopy_product_domain R n A U.
have eAU : AU = @setT Z.
  rewrite /AU /current_homotopy_product_domain.
  have eTime : @current_homotopy_time_domain R A = @setT (R_n R 1).
    by apply: funext=> y; apply: propext; split.
  by rewrite eTime current_cartesian_full_domain.
have hC : @is_current_homotopy_class R n n A U U (fun _ => 0) id H 1%N :=
  conj hH.1 (hH.2 1%N).
have h := @current_homotopy_exterior_differential R n n k A U U (fun _ => 0) id H hC t x eta
  Logic.I Logic.I.
have hTop : exterior_first_inclusion (R_n R 1) (euclidean_one_embed (1:R) - euclidean_one_embed 0) = Top.
  by rewrite scalar_segment_velocity subr0 scale1r.
have hAffine a b : A a -> U b -> @current_homotopy_slice_map R n n H a b =
    (1-a) *: (0:X) + a *: b.
  by move=> _ _; exact: CurrentConeHomotopy.laws.
have eV := @current_affine_homotopy_time_velocity R n n A U U (fun _ => 0) id H hH
  hAffine t x Logic.I Logic.I.
have eS : @current_homotopy_slice_map R n n H t = @current_dilation_map R n t.
  by apply: funext=> y; rewrite (hAffine t y Logic.I Logic.I) scaler0 add0r current_dilation_mapE.
rewrite hTop eV /= subr0 eS current_dilation_differential in h.
change (exterior_power_map (hom_as_linear
    (@current_map_differential R (1+n)%N n AU H (Pt t x))) (1+k)%N (P Top eta) =
  exterior_product (exterior_first_inclusion X x)
    (exterior_power_map (hom_as_linear (@current_dilation_hom R n t)) k eta)) in h.
by rewrite eAU in h.
Qed.
End CurrentConeRadialProductDifferential.
