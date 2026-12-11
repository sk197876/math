(** Allard (1972), 2.5, printed p. 422; blueprint new:charts: the formula
    pi_Tan(M,x) = L(x) o (L(x)^* o L(x))^{-1} o L(x)^* with
    L(x) = D psi(phi(x)) for a chart (W, Y, phi, psi) of Federer 3.1.19(4),
    and the smoothness of [M ∋ x ↦ pi_Tan(M,x)]. The formula defines a
    map of class infinity on the whole chart domain W. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology.
From Federer Require Import Hom TensorUP LinearBasis GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct InnerNorm HilbertFormCompactness
  HomInner HomCompositionDeterminant NormFiniteLinearBound RealNormUP
  NormDifferentialUP NormClassOneUP NormClassOneActualField NormRegularity
  NormRegularityOperations NormRegularityLinearMaps HomOperatorNorm
  HomSpaceTopology NormOperatorNormUP ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearOne ContinuousMultilinearSealed
  NormHigherDifferentialUP NormHigherDifferentialFirst NormClassHigherDerivative
  NormSmoothFields EuclideanHomOperator EuclideanHomInnerCharts
  EuclideanHomRegularity EuclideanHomCompositionBound
  EuclideanRectangularAdjoint FiniteNormCalculusTransport NormOpenDomainLaws
  AlgebraUP AlgebraInverseUP AlgebraInverse AlgebraInverseSealed
  PartialFunctionUP PartialFunctionExtensionUP PartialFunctionExtensionSealed
  ContinuousOperatorUP ContinuousOperatorSealed ContinuousOperatorAlgebraUP
  ContinuousOperatorAlgebraSealed ContinuousOperatorAlgebraLaws
  NormAlgebraInverseSmooth NormLinearIsometryInverse
  EuclideanOwnNormCompleteness CompleteMetricUP NormMetric TangentConeUP
  NormCoordinateSystemUP NormBoundedLinearTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardProjectionFormula AllardProjectionContinuity AllardProjectionSmooth
  AllardSubmanifoldCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ChartTangentProjector.
Variable R : realType.
Variables n m : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).

(** Source for [submanifold_chart_tangent_projector_smooth]: blueprint
    new:charts. For a chart (W, Y, phi, psi) there are a raw differential
    field D psi of class infinity on Y and a map P of class infinity on W
    such that, for x in M intersect W, P(x) is the orthogonal projection
    of rank m onto Tan(M, x) and P(x) = L o (L^* o L)^{-1} o L^* with
    L = D psi(phi(x)). Outside W the formula is evaluated at phi(a), which
    keeps it defined everywhere without changing it on W. *)
Theorem submanifold_chart_tangent_projector_smooth
    (M : set (E n)) (a : E n) (W : set (E n)) (Y : set (E m))
    (phi : E n -> E m) (psi : E m -> E n) :
  is_submanifold_chart M a W Y phi psi ->
  exists (Dpsi : E m -> Hom (E m) (E n)) (P : E n -> Hom (E n) (E n)),
  [/\ forall u, Y u -> has_norm_differential (N m) (N n) Y psi u (Dpsi u),
    norm_class_all_orders (hN n)
      (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)) W P &
    forall x, M x -> W x ->
    [/\ is_orthogonal_projector (@euclidean_inner_productP R n)
          (@coordinate_basisP R n) m (P x),
      forall y, (exists z, P x z = y) <-> norm_tangent_cone (N n) M x y &
      exists Q : Hom (E m) (E m),
      [/\ hom_comp Q (hom_comp (euclidean_rectangular_adjoint (Dpsi (phi x)))
            (Dpsi (phi x))) = hom_of_linear (linear_id (E m)),
        hom_comp (hom_comp (euclidean_rectangular_adjoint (Dpsi (phi x)))
            (Dpsi (phi x))) Q = hom_of_linear (linear_id (E m)) &
        P x = hom_comp (Dpsi (phi x))
            (hom_comp Q (euclidean_rectangular_adjoint (Dpsi (phi x))))]]].
Proof.
move=> hC.
have hWa := submanifold_chart_mem hC.
have hYa : Y (phi a) := submanifold_chart_forward_range hC hWa.
pose phic x := if pselect (W x) is left _ then phi x else phi a.
have hphicW x : W x -> phic x = phi x.
  by move=> hx; rewrite /phic; case: pselect.
have hphicY x : Y (phic x).
  rewrite /phic; case: (pselect (W x))=> [hx|_] /=; last exact: hYa.
  exact: (submanifold_chart_forward_range hC hx).
have [Dpsi [hDpsiClass hDpsi]] :=
  @smooth_euclidean_raw_differential R m n Y psi
    (submanifold_chart_psi_smooth hC).
have [Dphi hDphi] := (norm_class_firstP (hN n) (hN m) W phi).1
  (submanifold_chart_phi_smooth hC 1%N).
have hWint x : W x -> norm_domain_interior (N n) W x.
  move=> hx; apply: (proj2 (@norm_domain_interior_neighbourhood R (E n) (N n)
    (hN n) W x)).
  exact: (open_nbhs_nbhs (conj (submanifold_chart_open_domain hC) hx)).
pose I : Hom (E m) (E m) := hom_of_linear (linear_id (E m)).
have hIdem (v : E m) : I (I v) = I v by [].
have hSymm (v w : E m) : @euclidean_inner_product R m (I v) w =
    @euclidean_inner_product R m v (I w) by [].
have hFrame : is_orthogonal_projector (@euclidean_inner_productP R m)
    (@coordinate_basisP R m) m
    (frame_projector (@euclidean_inner_productP R m) (@coordinate_basis R m)).
  exact (@frame_projector_orthogonal_projector R (E m)
    (@euclidean_inner_product R m) (@euclidean_inner_productP R m) m
    (@coordinate_basis R m) (@coordinate_basisP R m) m (@coordinate_basis R m)
    (@coordinate_basis_orthonormal R m)).
have hFrameI : frame_projector (@euclidean_inner_productP R m)
    (@coordinate_basis R m) = I.
  apply: hom_ext=> v; rewrite frame_projectorE /I hom_of_linearE /=.
  symmetry; exact (@orthonormal_expansion R (E m)
    (@euclidean_inner_product R m) (@euclidean_inner_productP R m) m
    (@coordinate_basis R m) (@coordinate_basisP R m)
    (@coordinate_basis_orthonormal R m) v).
have hIProjector : is_orthogonal_projector (@euclidean_inner_productP R m)
    (@coordinate_basisP R m) m I.
  by rewrite -hFrameI.
have hLeft x : cancel (Dpsi (phic x)) (Dphi (psi (phic x))).
  have hy := hphicY x.
  exact: (submanifold_chart_differential_left_inverse hC hy (hDpsi _ hy)
    (norm_class_one_differential hDphi
      (submanifold_chart_backward_range hC hy).2)).
have hA x : injective (projection_formula_operator (Dpsi (phic x)) I).
  apply: (projection_formula_operator_injective (Dpsi (phic x)) hIdem hSymm).2.
  move=> v _ hv; by rewrite -(hLeft x v) hv linear0.
have hL k : norm_class (hN n) (@euclidean_operator_norm_is_norm R m n)
    W (fun x => Dpsi (phic x)) k.
  have hphic : norm_class (hN n) (hN m) W phic k.
    exact: (norm_class_domain_agreement (fun x hx => esym (hphicW x hx))
      (submanifold_chart_phi_smooth hC k)).
  exact (@norm_class_compose_on R (E n) (E m) (Hom (E m) (E n)) (N n) (N m)
    (@euclidean_operator_norm R m n) (hN n) (hN m)
    (@euclidean_operator_norm_is_norm R m n) W Y phic Dpsi k
    (fun x _ => hphicY x) hphic (hDpsiClass k)).
have hLSmooth : norm_class_all_orders (hN n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R m n)) W
    (fun x => Dpsi (phic x)).
  move=> k; exact ((@euclidean_operator_inner_norm_class R (E n) (N n) (hN n) n
    (@coordinate_basis R n) (@coordinate_basisP R n) m n W
    (fun x => Dpsi (phic x)) k).1 (hL k)).
have hISmooth : norm_class_all_orders (hN n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R m m)) W (fun _ => I).
  move=> k; exact (@norm_class_constant R (E n) (Hom (E m) (E m)) (N n)
    (inner_norm (@euclidean_hom_inner_productP R m m)) (hN n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R m m)) W I k hWint).
have hSmooth : norm_class_all_orders (hN n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)) W
    (fun x => (allard_projection_formula_map hA) x).
  exact (@projection_formula_norm_class_all_orders R (E n) (N n) (hN n) n
    (@coordinate_basis R n) (@coordinate_basisP R n) m n W
    (fun x => Dpsi (phic x)) (fun _ => I) hA hLSmooth hISmooth).
have hOpI x : projection_formula_operator (Dpsi (phic x)) I =
    hom_comp (euclidean_rectangular_adjoint (Dpsi (phic x))) (Dpsi (phic x)).
  apply: hom_ext=> v; rewrite projection_formula_operatorE hom_compE.
  exact: addrK.
exists Dpsi, (fun x => (allard_projection_formula_map hA) x); split.
- exact: hDpsi.
- exact: hSmooth.
move=> x hMx hWx.
have [_ _ hTan] := submanifold_chart_tangent hC hMx hWx
  (norm_class_one_differential hDphi hWx)
  (hDpsi _ (submanifold_chart_forward_range hC hWx)).
rewrite -(hphicW x hWx) in hTan *.
split.
- exact: (@projection_formula_orthogonal_projector R m n m (Dpsi (phic x)) I
    hIProjector (@hA x)).
- move=> y; rewrite hTan.
  rewrite (@projection_formula_map_image R m n (Dpsi (phic x)) I (@hA x)
    hIdem y).
  split=> [[z <-]|[z _ <-]]; first by exists z.
  by exists z.
- exists (@projection_formula_inverse R m n (Dpsi (phic x)) I (@hA x)); split.
  + rewrite -(hOpI x); apply: hom_ext=> v.
    by rewrite hom_compE (@projection_formula_inverseK R m n (Dpsi (phic x)) I
      (@hA x) v).
  + rewrite -(hOpI x); apply: hom_ext=> v.
    by rewrite hom_compE (@projection_formula_inverseKV R m n (Dpsi (phic x)) I
      (@hA x) v).
  + apply: hom_ext=> v.
    rewrite /allard_projection_formula_map projection_formula_mapE.
    by rewrite !hom_compE.
Qed.

End ChartTangentProjector.
