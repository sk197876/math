(** Federer (1969), 4.3.14, p. 453: the test obtained by taking the
    right interior with the radial unit vector. Away from the origin
    this is the original smooth vector operation of 4.1.7, p. 355. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom HomogeneousHom TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology NormRegularity
  NormRegularityOperations NormRegularityLocal NormRegularityBilinear
  NormFiniteBilinearBound InnerNorm InnerNormalization InnerNormalizationSmooth
  HilbertFormCompactness AlternatingForms AlternatingExtension AlternatingPairing AlternatingSum HomogeneousSum
  ExteriorAlgebra ExteriorGrading ExteriorPowers GradedComponents RightInterior
  InteriorOneDegree SmoothFunctionSpaceUP SmoothFunctionSupport SmoothTestSpaces
  SmoothTestEvaluation SmoothCompactSet SmoothTestCompactRepresentation
  CurrentCoefficientNorms CurrentCoefficientCompleteness CurrentOpenIdentitySmooth
  CurrentSpaces CurrentSupportGeometry MapSliceLocalFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation DT j := (@current_test_space R h2 n U hU j).
Local Notation E j := (@current_smooth_space R h2 n U hU j).
Local Notation ev j := (@current_smooth_value R h2 n U hU j).
Local Notation val j := (@current_test_value R h2 n U hU j).
Local Notation hE j := (@current_smooth_space_laws R h2 n U hU j).
Local Notation spt j := (@current_test_support R h2 n j U hU).
Local Notation A j := (A_m X R^o j).
Local Notation M j := (@current_form_comass R h2 n j).
Local Notation hM j := (@current_form_comass_real_norm R h2 n j).
Local Notation inc j := (smooth_test_inclusion (hE j)).

Local Lemma current_cone_test_interior_bilinear :
  bilinear (fun (u : X) (phi : A k.+1) => v_interior u phi).
Proof.
split.
- move=> phi a u w.
  apply: pairing_ext=> xi.
  rewrite ((@pairing_bilinear R X R^o k).2 xi).
  have hP (b : A k) : pairing xi b = form_homogeneous b (component_val xi)
    by rewrite pairing_form_homogeneous.
  by rewrite !hP !v_interior_homE (@exterior_generator_linear R X a u w)
    ((wedge_bilinear X).2 _) linearP.
- move=> u a phi psi.
  exact: (@v_interior_linear R X u k a phi psi).
Qed.

(** Federer (1969), 4.1.1, pp. 343–345, and 4.1.7, p. 355.
    The compact test of 4.3.14, p. 453, has support in the support
    of the original test. Its coefficient is identically zero near
    the origin whenever the original test is supported away from it. *)
Lemma current_cone_radial_test (phi : DT k.+1) : ~ spt k.+1 phi 0 ->
  exists psi : DT k,
    (forall x, val k psi x = v_interior (inner_normalize ip x) (val k.+1 phi x)) /\
    spt k psi `<=` spt k.+1 phi.
Proof.
move=> hOff.
pose F x := v_interior (inner_normalize ip x) (val k.+1 phi x).
pose P := [set x : XT | x != (0 : X)].
pose B := spt k.+1 phi.
have hB : @compact XT B := smooth_test_support_compact (hE k.+1) phi.
have hBc := compact_closed (@metric_hausdorff R XT) hB.
have hP : @open XT P.
  have h0 : @closed XT [set (0 : X)].
    apply: accessible_closed_set1; apply: hausdorff_accessible; exact: metric_hausdorff.
  have hEq : P = ~` [set (0 : X)].
    apply: funext=> x; apply: propext; split.
    - by move=> hx e0; move: hx; rewrite /P /= e0 eqxx.
    by move=> hx; apply/eqP.
  by rewrite hEq; apply: closed_openC.
have hPInt x (hx : P x) : norm_domain_interior N P x.
  apply: (@norm_domain_interior_neighbourhood R X N hN P x).2.
  by move: hP; rewrite openE=> h; exact: h x hx.
have hZero x : ~ B x -> F x=0.
  move=> hx.
  rewrite /F (@map_slice_test_value_outside R h2 n U hU k.+1 phi x Logic.I hx).
  exact: (bil0r current_cone_test_interior_bilinear _).
have [l [b hb]] := @current_form_finite_basis R h2 n k.+1.
have hBil := @norm_finite_bilinear_bounded R X (A k.+1) (A k) N (M k.+1) (M k)
  hN (hM k.+1) (hM k) n l (@coordinate_basis R n) b (@coordinate_basisP R n) hb
  _ current_cone_test_interior_bilinear.
have hF : norm_class_all_orders hN (hM k) U F.
  move=> j; apply: norm_class_local_representatives=> x _.
  case: (pselect (P x))=> hx.
  - exists P,F; split=> //; split; first by [].
    split=> //.
    apply: (@norm_class_bilinear R X X (A k.+1) (A k)
      N N (M k.+1) (M k) hN hN (hM k.+1) (hM k) P
      (inner_normalize ip) (val k.+1 phi) (fun u b => v_interior u b) j hBil).
    + exact: (inner_normalize_norm_class (@current_open_identity_smooth R n P hPInt j)
        (fun y hy => hy)).
    have hPhi := smooth_function_evaluation_smooth (hE k.+1) (inc k.+1 phi) j.
    exact: (@norm_class_open_restriction R X (A k.+1) N (M k.+1) hN (hM k.+1)
      U P _ j (fun _ _ => Logic.I) hPInt hPhi).
  have hx0 : x=0.
    by apply/eqP/negPn/negP.
  exists (~` B),(fun _ => 0); split; first by rewrite hx0.
  split; first by [].
  split; last by move=> y hy; rewrite hZero.
  apply: norm_class_constant=> y hy.
  apply: (@norm_domain_interior_neighbourhood R X N hN (~` B) y).2.
  have ho := closed_openC hBc.
  by move: ho; rewrite openE=> h; exact: h y hy.
pose K := @Build_smooth_compact_set R X N hN U B (fun _ _ => Logic.I) hB.
have [psi [hPsi hSupp]] := @smooth_test_represents_with_support R X (A k) N (M k)
  hN (hM k) U (E k) (ev k) (hE k) K F hF hZero.
exists psi; split; last exact hSupp.
by move=> x; exact: hPsi x Logic.I.
Qed.
End CurrentConeRadialTest.
