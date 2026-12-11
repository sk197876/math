(** Federer (1969), 4.3.17(1), p. 457. The complete class-one
    image of an affine plane has the actual rescaled chart
    limit and its exact oriented tangent-plane action. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  NormDiffeomorphismUP NormLocalLipschitzScalarProduct NormClassOneUP
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  FiniteCoordinates EuclideanInjectiveRetraction EuclideanLinearJacobian
  ExteriorGrading FiniteExteriorPowers ExteriorMaps TangentConeUP
  AssociatedSubspace ModuleQuotient
  CurrentSpaces CurrentCoefficientNorms CurrentMapDifferential
  CurrentDensityAction
  CurrentProperSupport CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardSmooth
  EuclideanFundamentalCurrent FlatCurrentsUP IntegralCurrentLocalClasses
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentLocallyFlat SubmanifoldOrientationDiffeomorphism
  SubmanifoldDiffeomorphismOrientationUP
  SubmanifoldDiffeomorphismOrientationSealed
  SubmanifoldDiffeomorphismCurrentProper NormDiffeomorphismSubmanifoldImage
  HausdorffMeasure MeasureRestriction CurrentTangentLocalFlat
  CurrentTangentRescaling CurrentTangentAffineModel
  CurrentTangentAffineOrientation
  CurrentTangentAffineLocalMeasure CurrentTangentAffineJacobianAction
  CurrentTangentLinearOrientation CurrentTangentDerivativeOrientation
  CurrentTangentImageGerm CurrentTangentLipschitzComposition
  CurrentTangentDiffeomorphicChart CurrentTangentChartScaling
  CurrentTangentChartActualLimit
  LipschitzUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDiffeomorphicPlane.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables j n : nat.
Local Notation m := j.+1.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation Im i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation Local i j :=
  (@is_locally_metric_lipschitz R (XT i) (XT j) (Full i)).
Local Notation Flat i := (@is_locally_flat_current R h2 i m (Full i) (hFull i)).
Local Notation Proper i j T f :=
  (@is_current_proper_on_support R h2 i j m (Full i) (hFull i)
    (Full j) T f (Im i)).
Local Notation Push i j f hf T hT hp :=
  (@CurrentLipschitzPushforward.value R h2 i j m (Full i) (Full j)
    (hFull i) (hFull j) f (Im i) hf T hT hp).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Local Notation V :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation H := (@hausdorff_measure R (IT n) m).
Hypothesis hmn : (m <= n)%N.
Variables (g h : X n -> X n).
Hypothesis hG : is_norm_diffeomorphism (hNX n) (hNX n)
  (Full n) (Full n) g h 1%N.
Variables (i : Hom (X m) (X n)) (k : Hom (X n) (X m)).
Hypothesis hi : cancel i k.
Variable b : X n.
Local Notation f := (fun x : X m => b + i x).
Local Notation F := (fun x : X m => g (f x)).
Local Notation U := (f @` (Full m)).
Local Notation B := (g @` U).
Local Notation UT := [the topologicalType of set_type (U : set (XT n))].
Local Notation BT := [the topologicalType of set_type (B : set (XT n))].
Local Notation S := (@current_tangent_affine_model R h2 n m i k hi b).
Local Notation xi := ((@euclidean_linear_jacobian R m n m i)^-1 *:
  exterior_power_map (hom_as_linear i) m
    (e_lambda (@coordinate_basis R m) (ord_tuple m))).
Variables (c d : R).
Hypotheses (hc : 0 < c) (hd : 0 < d).
Hypothesis hCL : forall x y, NX n (g x - g y) <= c * NX n (x-y).
Hypothesis hDL : forall x y, NX n (h x - h y) <= d * NX n (x-y).
Hypothesis hg : Local n n g.
Hypothesis hS : Flat n S.
Hypothesis hPS : Proper n n S g.
Local Notation T := (Push n n g hg S hS hPS).

(** Source for [current_tangent_diffeomorphic_plane]:
    The oriented current cut from this whole image is the model for the
    interior of a polyhedral cell on p. 457. *)
Theorem current_tangent_diffeomorphic_plane :
  exists chi : BT -> V,
    @is_submanifold_orienting_field R h2 n m B chi /\
    @is_submanifold_orientation_current R h2 n m (Full n) (hFull n) B chi T /\
    forall z : BT, exists P : C n,
      @is_current_density_action R h2 n m
        (measure_restrict H (norm_tangent_cone (NX n) B (set_val z)))
        (fun _ => chi z) P /\
      @is_current_local_flat_limit_at_infinity R h2 n m
        (fun r hr => @current_tangent_rescale R h2 n m (set_val z) r hr T) P.
Proof.
pose zeta (_ : UT) := (xi : V).
have hm : (0 < m)%N := ltn0Sn j.
have hPlane := @current_tangent_affine_plane_submanifold R n m i k hi b.
have hOrient := @current_tangent_affine_plane_orientation R h2 n m i k hi b hm.
have hAction := @current_tangent_affine_plane_orientation_action
  R h2 n m i k hi b hmn.
have hFin (K : set (XT n)) (hK : compact K) (_ : K `<=` Full n) :=
  @current_tangent_affine_plane_locally_finite R n m i k hi b hmn K hK.
pose chi := @SubmanifoldDiffeomorphismOrientation.value R h2 n m
  (Full n) (Full n) U g h hG (subsetT _) hm zeta hOrient.
have [hChi hAct] := @submanifold_orientation_diffeomorphism_values
  R h2 n m (Full n) (Full n) U (hFull n) (hFull n) g h hG (subsetT _)
  hPlane hFin hm zeta hOrient S hAction.
have hTAct : @is_submanifold_orientation_current R h2 n m
    (Full n) (hFull n) B chi T.
  pose hg0 := @norm_class_one_locally_metric_lipschitz R (X n) (X n)
    (NX n) (NX n) (hNX n) (hNX n) (Full n) g
    ((@norm_class_firstP R (X n) (X n) (NX n) (NX n) (hNX n) (hNX n)
      (Full n) g).1 (norm_diffeomorphism_forward_class hG)).
  pose hImage := @norm_diffeomorphism_maps R (X n) (X n) (NX n) (NX n)
    (hNX n) (hNX n) (Full n) (Full n) g h 1 hG.
  pose hp0 := @submanifold_diffeomorphism_current_proper R h2 n m
    (Full n) (Full n) (hFull n) g h hG S.
  pose hS0 := @submanifold_orientation_current_locally_flat R h2 n m
    (Full n) (hFull n) U zeta S (subsetT _) hPlane hFin hOrient hAction.
  rewrite (@current_lipschitz_pushforward_data_independent R h2 n n m
    (Full n) (Full n) (hFull n) (hFull n) g (Im n) hg hImage hg0 S hS hS0
    hPS hp0).
  exact hAct.
exists chi; split; first exact: submanifold_diffeomorphism_orientation_orients
  hChi.
split; first exact hTAct.
have hE := locally_integral_flat_current_is_locally_flat
  (locally_rectifiable_current_is_integral_flat
    (@current_tangent_fundamental_locally_rectifiable R h2 m)).
have hFF := @current_tangent_diffeomorphic_chart_class R n m g h hG i b.
have hF := @norm_class_one_locally_metric_lipschitz R (X m) (X n)
  (NX m) (NX n) (hNX m) (hNX n) (Full m) F
  ((@norm_class_firstP R (X m) (X n) (NX m) (NX n) (hNX m) (hNX n)
    (Full m) F).1 hFF).
pose hPF (Q : C m) := @current_tangent_diffeomorphic_chart_proper R h2 n m
  g h hG i k hi b Q.
pose hFSM := @current_tangent_affine_model_smooth R n m i b.
pose hFSP := @current_tangent_affine_model_proper R h2 n m i k hi E b.
have hFL := @norm_class_one_locally_metric_lipschitz R (X m) (X n)
  (NX m) (NX n) (hNX m) (hNX n) (Full m) f
  ((@norm_class_firstP R (X m) (X n) (NX m) (NX n) (hNX m) (hNX n)
    (Full m) f).1 (hFSM 1%N)).
pose A := Push m n f hFL E hE hFSP.
have eA : A = S := @current_lipschitz_pushforward_smooth R h2 m n m
  (Full m) (Full n) (hFull m) (hFull n) f (Im m) hFL hFSM E hE hFSP.
have hA : Flat n A by rewrite eA.
have hPA : Proper n n A g by rewrite eA.
have eT := @current_tangent_lipschitz_compose R h2 m n n m E f g hFL hg hF
  hE hFSP (hPF E) hA hPA.
have eTF : T = Push m n F hF E hE (hPF E).
  rewrite -eT; symmetry.
  exact: (@current_lipschitz_pushforward_congruence R h2 n n m (Full n)
    (Full n) (hFull n) (hFull n) g (Im n) hg A S hA hS hPA hPS eA).
have [a [e [ha he hBounds]]] := @current_tangent_diffeomorphic_chart_bounds
  R n m g h hG i k hi b c d hc hd hCL hDL.
move=> z.
have [y hy hz] := set_valP z.
have [x _ hxy] := hy.
pose L := @current_map_differential R n n (Full n) g (f x).
pose D := hom_comp L i.
have hD := @current_tangent_diffeomorphic_chart_derivative R n m g h hG i b x.
have hDLow := @current_tangent_chart_differential_lower R m n F x D a e hD
  hBounds.
have hInj : injective D.
  move=> x0 y0 hEq.
  have hB := hDLow (x0-y0).
  rewrite (linB (hom_linear D)) hEq subrr inner_norm0 in hB.
  have e0 : NX m (x0-y0) = 0.
    have hp := real_seminorm_nonnegative (hNX m).1 (x0-y0); nra.
  apply/eqP; rewrite -subr_eq0.
  apply/eqP; exact: ((hNX m).2 (x0-y0) e0).
have [p [_ hp]] := euclidean_injective_bounded_left_inverse hInj.
pose P := @current_tangent_affine_model R h2 n m D p hp 0.
have hLimit := @current_tangent_actual_chart_limit R h2 j n F x D
  a e ha he hFF hD hBounds hDLow hF hPF p hp hE.
have hZ : F x = set_val z by rewrite hxy hz.
pose u : UT := exist _ y (mem_set hy).
have eChi := @submanifold_diffeomorphism_orientation_value R h2 n m
  (Full n) U g zeta chi hChi u z hz.
have hX : set_val u = f x := esym hxy.
rewrite hX /zeta /= in eChi.
rewrite (@current_tangent_derivative_orientation R h2 n m i L (can_inj hi))
  in eChi.
have hC : norm_tangent_cone (NX n) B (set_val z) =
    [set v : X n | FedererSimple.T (chi z) v] :=
  submanifold_orienting_tangent (submanifold_diffeomorphism_orientation_orients
    hChi) z.
have hSpan := (@current_tangent_linear_orienting_vector R h2 n m D hInj hm).2.2.
have eCone : norm_tangent_cone (NX n) B (set_val z) =
    (fun z : X m => 0 + D z) @` Full m.
  rewrite hC eChi; apply/seteqP; split=> z0.
  - move=> hz0; have [u' hu'] := (hSpan z0).1 hz0.
    by exists u'; [exact: I|rewrite add0r].
  move=> [u' _ <-]; apply: (hSpan _).2; by exists u'; rewrite add0r.
exists P; split.
- rewrite eCone eChi; exact: (@current_tangent_affine_jacobian_action
    R h2 n m D 0 p hp hmn).
by rewrite -hZ eTF.
Qed.
End CurrentTangentDiffeomorphicPlane.
