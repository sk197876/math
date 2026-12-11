(** Federer (1969), 4.1.31, p. 391:
    after the actual 3.1.23 straightening,
    translate at its actual image
    of b, apply the earlier
    adapted first-coordinate chart and shrink
    the printed cube into the
    original controlled neighbourhood. The original
    straightening need not fix b. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals lra.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormDifferentialLinear NormClassOneUP NormRegularity NormOpenDomainLaws
  NormDiffeomorphismUP NormDiffeomorphismComposition NormTranslationDiffeomorphism
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  TangentConeUP SupportedStraighteningUP GaussGreenFirstNormalChartUP
  GaussGreenBoundaryStraighteningUP GaussGreenSmallCubeScale GaussGreenHalfBoxUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [gauss_green_boundary_straightening_from_controlled]:
    the affine normalization after 3.1.23
    in 4.1.31, p. 391.
    All controlled-ball and inverse-image conditions
    are derived internally; no global
    face identity or fixed-centre assertion
    is assumed about the original
    supported straightening. *)
Theorem gauss_green_boundary_straightening_from_controlled
    (R : realType) j (B : set (R_n R (j+1)%N)) b r
    (F0 g0 : R_n R (j+1)%N->R_n R (j+1)%N)
    beta gamma :
  B b -> 0<r ->
  is_controlled_tangent_straightening
    (inner_norm_real_norm (@euclidean_inner_productP R (j+1)%N))
    B b (1/2) r F0 g0 1%N ->
  @is_gauss_green_first_normal_chart R j B b beta gamma ->
  exists F g,@is_gauss_green_boundary_straightening R j B b F g.
Proof.
move=> hb hr hControlled hChart.
pose X := R_n R (j+1)%N.
pose Y := R_n R j.+1.
pose NX := inner_norm (@euclidean_inner_productP R (j+1)%N).
pose NY := inner_norm (@euclidean_inner_productP R j.+1).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R (j+1)%N).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R j.+1).
pose H x := beta (F0 x-F0 b).
pose J y := g0 (gamma y+F0 b).
have hTranslation := @norm_translation_diffeomorphism R X NX hNX (F0 b) 1%N.
have hShift := @norm_diffeomorphism_composition R X X X NX NX NX hNX hNX hNX
  (fun _=>True) (fun _=>True) (fun _=>True) F0 g0
  (fun x=>x-F0 b) (fun y=>y+F0 b) 1%N
  (controlled_straightening_diffeomorphism hControlled) hTranslation.
have hLinear := @norm_linear_diffeomorphism R X Y NX NY hNX hNY beta gamma 1%N
  (gauss_green_chart_forward_bounded hChart) (gauss_green_chart_inverse_bounded hChart)
  (gauss_green_chart_left_inverse hChart) (gauss_green_chart_right_inverse hChart).
have hD := @norm_diffeomorphism_composition R X X Y NX NX NY hNX hNX hNY
  (fun _=>True) (fun _=>True) (fun _=>True)
  (fun x=>F0 x-F0 b) (fun y=>g0 (y+F0 b)) beta gamma 1%N hShift hLinear.
change (is_norm_diffeomorphism hNX hNY (fun _=>True) (fun _=>True) H J 1%N) in hD.
have hCentre : H b=0 by rewrite /H subrr (lin0 (hom_linear beta)).
have hInverseCentre : J 0=b.
  have hLeft := @norm_diffeomorphism_left_inverse R X Y NX NY hNX hNY
    (fun _=>True) (fun _=>True) H J 1%N hD b Logic.I.
  by rewrite hCentre in hLeft.
have hRadius : 0<(1/2:R)*r by nra.
have hContinuous := norm_class_continuous (norm_diffeomorphism_inverse_class hD).
have [d [hd hClose]] := (@hContinuous 0 Logic.I).2 ((1/2:R)*r) hRadius.
have [s [hs hCube]] := @gauss_green_small_cube_scale R j.+1 d hd.
have hs0 : s!=0 := lt0r_neq0 hs.
pose IdY := hom_of_linear (@linear_id R Y).
pose L := s^-1*:IdY.
pose M := s*:IdY.
have hId : norm_bounded_linear NY NY IdY.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite hom_of_linearE mul1r.
have hL := @norm_bounded_linear_scale R Y Y NY NY hNY IdY s^-1 hId.
have hM := @norm_bounded_linear_scale R Y Y NY NY hNY IdY s hId.
have hLM : cancel L M.
  move=> y; by rewrite /L /M !hom_scaleE !hom_of_linearE scalerA
    mulfV // scale1r.
have hML : cancel M L.
  move=> y; by rewrite /L /M !hom_scaleE !hom_of_linearE scalerA
    mulVf // scale1r.
have hScale := @norm_linear_diffeomorphism R Y Y NY NY hNY hNY L M 1%N
  hL hM hLM hML.
pose F x := L (H x).
pose g y := J (M y).
have hFinal := @norm_diffeomorphism_composition R X Y Y NX NY NY hNX hNY hNY
  (fun _=>True) (fun _=>True) (fun _=>True) H J L M 1%N hD hScale.
have hOriginalCentre : NX (b-b)<(1/2:R)*r by rewrite subrr /NX inner_norm0.
have hTangentCentre := (controlled_straightening_local_plane hControlled
  (x:=b) hOriginalCentre).1 hb.
have hNormalCentre : beta (F0 b-b) ord0=0.
  exact: (gauss_green_chart_tangent_kernel hChart _).1 hTangentCentre.
exists F,g; constructor.
- exact: hFinal.
- by rewrite /F hCentre /L hom_scaleE hom_of_linearE scaler0.
- move=> y hy.
  have hInside := hClose (s*:y) Logic.I (hCube y hy).
  rewrite add0r hInverseCentre in hInside.
  change (is_true (NX (g y-b)<(1/2:R)*r)) in hInside.
  have hCore : beta (F0 (g y)-F0 b)=s*:y.
    change (H (J (s*:y))=s*:y).
    exact: (@norm_diffeomorphism_right_inverse R X Y NX NY hNX hNY
      (fun _=>True) (fun _=>True) H J 1%N hD (s*:y) Logic.I).
  have hVector : F0 (g y)-b=(F0 (g y)-F0 b)+(F0 b-b).
    by rewrite addrA subrK.
  have hCoordinate : beta (F0 (g y)-b) ord0=s*y ord0.
    rewrite hVector (linD (hom_linear beta)) !ffunE hCore hNormalCentre addr0.
    by rewrite ffunE.
  have hPlane := controlled_straightening_local_plane hControlled (x:=g y) hInside.
  rewrite (gauss_green_chart_tangent_kernel hChart) hCoordinate in hPlane.
  split.
  + move=> hBy; split; first exact hy.
    have hZero := congr1 (fun t : R=>s^-1*t) (hPlane.1 hBy).
    by rewrite mulrA mulVf // mul1r mulr0 in hZero.
  + move=> [_ hZero]; apply: hPlane.2; by rewrite hZero mulr0.
Qed.
