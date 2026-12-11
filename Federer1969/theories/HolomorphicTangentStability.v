(** Federer (1969), 4.2.29, pp. 434–435. The exact tangent
    of a holomorphic manifold is stable under multiplication
    by i, including in its paired real coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom Bilinear ScalarRestriction ComplexScalarSealed
  ComplexSubspaces ComplexGrassmannReal ComplexOrderedBases
  GrassmannAbbreviations GrassmannSubspaces SubspaceCarrier TensorUP
  ModuleQuotient FiniteCoordinates EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitianCoordinates
  ComplexEuclideanCoordinates ComplexEuclideanCoordinateTopology
  HolomorphicSubmanifoldUP HolomorphicDiffeomorphismUP
  HolomorphicDiffeomorphismReal HolomorphicDifferentialUP
  HolomorphicDifferentialExistence
  TangentConeUP TangentConeLocal TangentClosedSubspace
  NormDiffeomorphismTangent NormDiffeomorphismUP NormDiffeomorphismComposition
  NormDifferentialInverseIdentities NormDifferentialLinear
  NormOpenDomainLaws FiniteNormSubspaceClosed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicTangentStability.
Variable R : realType.
Variables n m : nat.
Local Notation C := (ComplexScalars.C R).
Local Notation X := (coordinate_space C n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) X).
Local Notation Y := (R_n R (n+n)).
Local Notation NX := (@holomorphic_coordinate_norm R n).
Local Notation hNX := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R
  (n+n))).
Local Notation e := (@coordinate_basis C n).
Local Notation he := (@coordinate_basisP C n).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation ii := (ComplexScalars.ii R).
Local Notation tangent := (@norm_tangent_cone R XR NX).
Variable S : set X.
Hypothesis hS : @is_holomorphic_submanifold R X NX hNX m S.
Variable b : X.
Hypothesis hb : S b.

(** Source for [holomorphic_manifold_tangent_complex_stable]:
    the positive complex orientation in Federer 4.2.29,
    p. 434 uses the complex stability of the original
    tangent under the holomorphic straightening chart. *)
Theorem holomorphic_manifold_tangent_complex_stable :
  forall v : X, tangent S b v -> tangent S b (ii*:v).
Proof.
have [U [U' [s [t [Z [hIb [hIso hImage]]]]]]] := @hS b hb.
have hUb := @norm_domain_interior_member R XR NX hNX U b hIb.
have hUb' := holomorphic_diffeomorphism_maps hIso hUb.
have [D [L [hL eL]]] := @holomorphic_differential_exists R X X NX NX
  hNX hNX U s (holomorphic_diffeomorphism_forward hIso) b hUb.
have [E [M [hM eM]]] := @holomorphic_differential_exists R X X NX NX
  hNX hNX U' t (holomorphic_diffeomorphism_inverse hIso) (s b) hUb'.
have hReal := @holomorphic_diffeomorphism_real R X NX hNX U U' s t 1%N hIso.
have hMap x (hx : U x) : U' (s x) :=
  @holomorphic_diffeomorphism_maps R X NX hNX U U' s t hIso x hx.
have hInv x (hx : U x) : t (s x) = x :=
  @holomorphic_diffeomorphism_left_inverse R X NX hNX U U' s t hIso x hx.
have hComp := @norm_differentials_left_inverse R XR XR NX NX hNX hNX
  U U' s t b L M hMap hInv hL hM.
have hCan : cancel L M.
  move=> v; exact: (congr1 (fun F : Hom XR XR => F v) hComp).
have hInj := can_inj hCan.
have hTan := @norm_diffeomorphism_tangent_image R XR XR NX NX hNX hNX
  U S U' s t 1%N b L (leqnn 1) hReal hUb hL.
have [Zr hZr] := @complex_grassmann_real R X m Z.
have hZRClosed := @finite_norm_subspace_closed R XR NX hNX (n+n)
  (@ordered_real_basis R X n e) (@ordered_real_basisP R X n e he)
  (grassmann_val Zr) (m+m) (grassmann_proof Zr).
have hSb : (s @` (S `&` U)) (s b) by exists b; split.
have hTarget : grassmann_val Zr (s b).
  rewrite hImage in hSb.
  exact: (hZr _).2 hSb.1.
have eRegion : [set x | grassmann_val Z x /\ U' x] =
    (grassmann_val Zr : set XR) `&` U'.
  apply/seteqP; split=> x [hx hU']; split=> //;
    by [apply/hZr | apply/hZr].
rewrite hImage eRegion
  (norm_tangent_open_restriction (grassmann_val Zr)
  (norm_differential_interior hM))
  (@norm_tangent_closed_subspace R XR NX hNX (grassmann_val Zr) (s b)
    hZRClosed hTarget) in hTan.
move=> v hv.
have hvI : (L @` tangent S b) (L v) by exists v.
have hvZ : grassmann_val Z (L v).
  rewrite hTan in hvI; exact: (hZr _).1 hvI.
have hLZ : grassmann_val Z (L (ii*:v)).
  have e : L (ii*:v) = ii*:L v.
    by rewrite -!eL (linZ (hom_linear D)).
  rewrite e; exact: (@subspace_scale C X (grassmann_val Z) ii (L v) hvZ).
have hw : (L @` tangent S b) (L (ii*:v)).
  by rewrite hTan; apply: (hZr _).2.
have [w hWit e] := hw.
have ew : w = ii*:v := hInj w (ii*:v) e.
by rewrite -ew.
Qed.

(** Source for [holomorphic_paired_tangent_complex_stable]:
    carry the complex tangent of Federer 4.2.29, p. 434
    by the actual real coordinates of 3.4.12. *)
Theorem holomorphic_paired_tangent_complex_stable :
  forall v : X,
    @norm_tangent_cone R Y NY (unpair @^-1` S) (pair b) (pair v) ->
    @norm_tangent_cone R Y NY (unpair @^-1` S) (pair b) (pair (ii*:v)).
Proof.
have hCan : cancel pair unpair := @complex_real_coordinatesK R n.
have hInv : cancel unpair pair := @complex_from_real_coordinatesK R n.
have hPair := @complex_real_coordinate_hom_bounded R n.
have hUnpair := @complex_from_real_coordinate_hom_bounded R n.
have hIso := @norm_linear_diffeomorphism R XR Y NX NY hNX hNY pair unpair
  1%N hPair hUnpair hCan hInv.
have hD := @norm_differential_linear R XR Y NX NY hNX hNY setT b pair
  (@norm_full_domain_interior R XR NX b) hPair.
have hTan := @norm_diffeomorphism_tangent_image R XR Y NX NY hNX hNY
  setT S setT pair unpair 1%N b pair (leqnn 1) hIso Logic.I hD.
have eImage : pair @` (S `&` setT) = unpair @^-1` S.
  apply/seteqP; split=> y.
  - by move=> [x [hx _] <-]; change (S (unpair (pair x))); rewrite hCan.
  move=> hy; exists (unpair y); [by split | exact: hInv y].
rewrite eImage in hTan.
move=> v hv.
have hV : (pair @` tangent S b) (pair v) by rewrite hTan.
have [w hw e] := hV.
have eW : w = v := can_inj hCan e.
rewrite eW in hw.
have hh := holomorphic_manifold_tangent_complex_stable hw.
rewrite -hTan.
by exists (ii*:v).
Qed.
End HolomorphicTangentStability.
