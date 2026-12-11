(** Supporting Allard (1972), 2.5, blueprint new:charts: smoothness of
    the projection formula. The algebraic map and its projection laws are
    in AllardProjectionFormula.v; this module supplies the class calculus.
    Inversion is done in the Euclidean operator norm, with publicly proved
    norm changes for the Euclidean Hilbert-norm composition and adjoint
    operations. A fixed raw first-differential field is also constructed
    for use by chart parametrisations. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals topology.
From Federer Require Import Hom TensorUP LinearBasis GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm HilbertFormCompactness HomInner HomCompositionDeterminant
  NormFiniteLinearBound RealNormUP NormDifferentialUP NormClassOneUP NormClassOneActualField NormRegularity NormRegularityOperations
  NormRegularityLinearMaps HomOperatorNorm HomSpaceTopology NormOperatorNormUP
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne
  ContinuousMultilinearSealed NormHigherDifferentialUP NormHigherDifferentialFirst
  NormClassHigherDerivative NormSmoothFields EuclideanHomOperator EuclideanHomInnerCharts
  EuclideanHomRegularity EuclideanHomCompositionBound EuclideanRectangularAdjoint
  FiniteNormCalculusTransport NormOpenDomainLaws AlgebraUP AlgebraInverseUP AlgebraInverse
  AlgebraInverseSealed PartialFunctionUP PartialFunctionExtensionUP PartialFunctionExtensionSealed
  ContinuousOperatorUP ContinuousOperatorSealed ContinuousOperatorAlgebraUP
  ContinuousOperatorAlgebraSealed ContinuousOperatorAlgebraLaws NormAlgebraInverseSmooth
  NormLinearIsometryInverse EuclideanOwnNormCompleteness CompleteMetricUP NormMetric
  TangentConeUP.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardProjectionFormula AllardProjectionContinuity AllardSubmanifolds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormChanges.
Variable R : realType.
Variable X : lmodType R.
Variables (NX : X -> R) (hNX : is_real_norm NX).
Variables (d : nat) (b : 'I_d -> X) (hb : is_basis b).

(** Supporting [projection_formula_norm_class]: the two proved changes
    between the Euclidean operator and Hilbert norms on rectangular Hom
    spaces. Only public norm-equivalence interfaces are used. *)
Lemma euclidean_operator_inner_norm_class m n (A : set X)
    (f : X -> Hom (R_n R m) (R_n R n)) k :
  (norm_class hNX (@euclidean_operator_norm_is_norm R m n) A f k ->
    norm_class hNX (inner_norm_real_norm (@euclidean_hom_inner_productP R m n)) A f k) /\
  (norm_class hNX (inner_norm_real_norm (@euclidean_hom_inner_productP R m n)) A f k ->
    norm_class hNX (@euclidean_operator_norm_is_norm R m n) A f k).
Proof.
split=> hf.
- apply: (@norm_class_finite_norm_change R X (Hom (R_n R m) (R_n R n))
    NX NX (@euclidean_operator_norm R m n)
    (inner_norm (@euclidean_hom_inner_productP R m n)) hNX hNX
    (@euclidean_operator_norm_is_norm R m n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R m n)) d b hb _ _
    (@hom_rank_one_baseP R (R_n R m) (R_n R n) m n
      (@coordinate_basis R m) (@coordinate_basisP R m)
      (@coordinate_basis R n) (@coordinate_basisP R n)) A f k).
  exact: hf.
- apply: (@norm_class_finite_norm_change R X (Hom (R_n R m) (R_n R n))
    NX NX (inner_norm (@euclidean_hom_inner_productP R m n))
    (@euclidean_operator_norm R m n) hNX hNX
    (inner_norm_real_norm (@euclidean_hom_inner_productP R m n))
    (@euclidean_operator_norm_is_norm R m n) d b hb _ _
    (@hom_rank_one_baseP R (R_n R m) (R_n R n) m n
      (@coordinate_basis R m) (@coordinate_basisP R m)
      (@coordinate_basis R n) (@coordinate_basisP R n)) A f k).
  exact: hf.
Qed.

End NormChanges.

Section ProjectionMapDefinition.
Variable R : realType.
Variables n p : nat.
Variable X : lmodType R.
Local Notation Rn := (R_n R n).
Local Notation Rp := (R_n R p).
Variables (L : X -> Hom Rn Rp) (S : X -> Hom Rn Rn).
Hypothesis hA : forall x, injective (projection_formula_operator (L x) (S x)).

(** Source for [allard_projection_formula_map]: blueprint
    new:projection_formula and new:charts: the map [x ↦ P(L(x), S(x))]
    of the projection formula along a family of pairs with injective A.
    Definition. *)
Definition allard_projection_formula_map : X -> Hom Rp Rp :=
  fun x => @projection_formula_map R n p (L x) (S x) (@hA x).

(** Source for [allard_projection_formula_inverse]: blueprint
    new:projection_formula: the map [x ↦ A(L(x), S(x))^{-1}]. Definition. *)
Definition allard_projection_formula_inverse : X -> Hom Rn Rn :=
  fun x => @projection_formula_inverse R n p (L x) (S x) (@hA x).

End ProjectionMapDefinition.

Section ProjectionSmooth.
Variable R : realType.
Variable X : lmodType R.
Variables (NX : X -> R) (hNX : is_real_norm NX).
Variables (d : nat) (b : 'I_d -> X) (hb : is_basis b).
Variables n p k : nat.
Local Notation Rn := (R_n R n).
Local Notation Rp := (R_n R p).
Local Notation Op q r := (@euclidean_operator_norm_is_norm R q r).
Local Notation HOp q r := (inner_norm_real_norm (@euclidean_hom_inner_productP R q r)).
Variables (A : set X) (L : X -> Hom Rn Rp) (S : X -> Hom Rn Rn).
Hypothesis hA : forall x, injective (projection_formula_operator (L x) (S x)).

(** Source for [projection_formula_norm_class]: the projection formula
    is of class k on the actual domain where its defining operator is
    injective. The operator inverse is the one already used by the
    algebraic projection formula; no new inverse is selected. *)
Theorem projection_formula_norm_class :
  norm_class hNX (HOp n p) A L k -> norm_class hNX (HOp n n) A S k ->
  norm_class hNX (HOp p p) A
    (fun x => (allard_projection_formula_map hA) x) k.
Proof.
move=> hL hS.
have hLa : norm_class hNX (HOp p n) A
    (fun x => euclidean_rectangular_adjoint (L x)) k.
  exact: (euclidean_hom_adjoint_norm_class hL).
have hLS : norm_class hNX (HOp n p) A (fun x => hom_comp (L x) (S x)) k.
  exact: (euclidean_hom_composition_norm_class hL hS).
have hLaLS : norm_class hNX (HOp n n) A
    (fun x => hom_comp (euclidean_rectangular_adjoint (L x))
      (hom_comp (L x) (S x))) k.
  exact: (euclidean_hom_composition_norm_class hLa hLS).
have hSLS : norm_class hNX (HOp n n) A
    (fun x => hom_comp (S x) (hom_comp (euclidean_rectangular_adjoint (L x))
      (hom_comp (L x) (S x)))) k.
  exact: (euclidean_hom_composition_norm_class hS hLaLS).
have hOpen x (hx : A x) : norm_domain_interior NX A x.
  exact: ((norm_class_continuous hL) x hx).1.
pose I : Hom Rn Rn := hom_of_linear (linear_id Rn).
have hI : norm_class hNX (HOp n n) A (fun _ => I) k.
  exact: (@norm_class_constant R X (Hom Rn Rn) NX
    (inner_norm (@euclidean_hom_inner_productP R n n)) hNX
    (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)) A I k hOpen).
have hOperator : norm_class hNX (HOp n n) A
    (fun x => projection_formula_operator (L x) (S x)) k.
  exact: (norm_class_subtract (norm_class_add hSLS hI) hS).
have hOperatorOp : norm_class hNX (Op n n) A
    (fun x => projection_formula_operator (L x) (S x)) k.
  exact: ((@euclidean_operator_inner_norm_class R X NX hNX d b hb n n A
    (fun x => projection_formula_operator (L x) (S x)) k).2 hOperator).
have hG : norm_class hNX (Op n n) A
    (fun x => (allard_projection_formula_inverse hA) x) k.
  pose Nn := inner_norm (@euclidean_inner_productP R n).
  pose hNn := inner_norm_real_norm (@euclidean_inner_productP R n).
  pose E : algebra R := @ContinuousOperatorAlgebra.space R Rn Nn hNn.
  pose J : Hom E (Hom Rn Rn) :=
    @ContinuousOperatorAlgebra.evaluation R Rn Nn hNn.
  pose EN : E -> R := @ContinuousOperatorAlgebra.norm R Rn Nn hNn.
  have hE : is_continuous_operator_algebra Nn J EN :=
    ContinuousOperatorAlgebra.laws hNn.
  have hEInj : injective J := continuous_operator_injective (operator_algebra_space hE).
  have hNormNorm u : @euclidean_operator_norm R n n (J u) = EN u.
    have hEu : is_norm_operator_norm Nn Nn (J u) (@euclidean_operator_norm R n n (J u)).
      constructor.
      - exact: hom_operator_norm_nonnegative.
      - move=> x; exact: hom_operator_norm_bound x.
      - move=> C hC hBound; exact: hom_operator_norm_least hC hBound.
    have hFirst : is_norm_operator_norm Nn Nn (J u) (EN u) :=
      continuous_operator_norm_laws (operator_algebra_space hE) u.
    have hSecond : is_norm_operator_norm Nn Nn (J u)
      (@euclidean_operator_norm R n n (J u)) := hEu.
    have hNormEquality : EN u = @euclidean_operator_norm R n n (J u).
      exact: (@norm_operator_unique R Rn Rn Nn Nn (J u) (EN u)
        (@euclidean_operator_norm R n n (J u)) hFirst hSecond).
    change (@euclidean_operator_norm R n n (J u) = EN u).
    exact: (esym hNormEquality).
  have hSurj A0 : exists u, J u = A0.
    exact: (continuous_operator_surjective (operator_algebra_space hE)
      (@norm_finite_linear_bounded R Rn Rn Nn Nn hNn hNn n
        (@coordinate_basis R n) (@coordinate_basisP R n) A0)).
  have [K [_ [hKRight hKNorm]]] := @norm_linear_isometry_inverse_exists R E (Hom Rn Rn)
    EN (@euclidean_operator_norm R n n) (operator_algebra_norm_is_norm hNn hE)
    (@euclidean_operator_norm_is_norm R n n) J hNormNorm hSurj.
  have hKBound : norm_bounded_linear (@euclidean_operator_norm R n n) EN K.
    exists 1; split; first exact: ler01.
    by move=> w; rewrite mul1r hKNorm.
  pose U := partial_function_domain (algebra_inverse E).
  pose T : E -> E := @PartialFunctionExtension.value E E (algebra_inverse E) (alg_one E).
  have hTlaw x y : partial_function_graph (algebra_inverse E) x y -> T x = y.
    exact: (@PartialFunctionExtension.laws E E (algebra_inverse E) (alg_one E) x y).
  have hTInv x : U x -> is_two_sided_algebra_inverse x (T x).
    move=> [y hy]; rewrite (hTlaw x y hy).
    exact: ((@algebra_inverse_graph R E x y).1 hy).
  have hTDomain x : U x -> U (T x).
    move=> [y hy]; rewrite (hTlaw x y hy).
    by exists x; exact: (algebra_inverse_involutive hy).
  have hTInvol x : U x -> T (T x) = x.
    move=> [y hy]; rewrite (hTlaw x y hy).
    exact: (hTlaw y x (algebra_inverse_involutive hy)).
  have hEmb x : U (K (projection_formula_operator (L x) (S x))).
    apply: (@algebra_inverse_domain R E (K (projection_formula_operator (L x) (S x)))).2.
    exists (K (@projection_formula_inverse R n p (L x) (S x) (@hA x))); split.
    - apply: hEInj.
      rewrite (operator_algebra_composition hE) (operator_algebra_identity hE) !hKRight.
      apply: hom_ext=> v.
      by rewrite hom_compE (@projection_formula_inverseKV R n p (L x) (S x) (@hA x) v) hom_of_linearE.
    - apply: hEInj.
      rewrite (operator_algebra_composition hE) (operator_algebra_identity hE) !hKRight.
      apply: hom_ext=> v.
      by rewrite hom_compE (@projection_formula_inverseK R n p (L x) (S x) (@hA x) v) hom_of_linearE.
  have hT : norm_class (operator_algebra_norm_is_norm hNn hE)
      (operator_algebra_norm_is_norm hNn hE) U T k.
    have hComplete : is_complete_metric_space (real_norm_metric_space (operator_algebra_norm_is_norm hNn hE)).
      exact: (@operator_algebra_complete R Rn Nn hNn E J EN hE
        (@euclidean_own_norm_complete R n)).
    pose Z := fun j => @ContinuousMultilinear.space R j E E EN EN
      (operator_algebra_norm_is_norm hNn hE) (operator_algebra_norm_is_norm hNn hE).
    pose ez := fun j => @ContinuousMultilinear.evaluation R j E E EN EN
      (operator_algebra_norm_is_norm hNn hE) (operator_algebra_norm_is_norm hNn hE).
    pose ZN := fun j => @ContinuousMultilinear.norm R j E E EN EN
      (operator_algebra_norm_is_norm hNn hE) (operator_algebra_norm_is_norm hNn hE).
    have hz := fun j => @ContinuousMultilinear.laws R j E E EN EN
      (operator_algebra_norm_is_norm hNn hE) (operator_algebra_norm_is_norm hNn hE).
    exact: (@norm_algebra_inverse_class_infinity R E EN (operator_algebra_norm_is_norm hNn hE)
      (operator_algebra_norm_product hE) hComplete Z ez ZN hz T hTInv k).
  have hJT : norm_class (operator_algebra_norm_is_norm hNn hE) (Op n n) U (fun x => J (T x)) k.
    exact (@norm_class_postcompose_linear R E E (Hom Rn Rn) EN EN
      (@euclidean_operator_norm R n n) (operator_algebra_norm_is_norm hNn hE)
      (operator_algebra_norm_is_norm hNn hE) (@euclidean_operator_norm_is_norm R n n)
      U T J k (norm_linear_isometry_bounded hNormNorm) hT).
  have hKE : norm_class hNX (operator_algebra_norm_is_norm hNn hE) A
      (fun x => K (projection_formula_operator (L x) (S x))) k.
    exact (@norm_class_postcompose_linear R X (Hom Rn Rn) E NX
      (@euclidean_operator_norm R n n) EN hNX (@euclidean_operator_norm_is_norm R n n)
      (operator_algebra_norm_is_norm hNn hE) A
      (fun x => projection_formula_operator (L x) (S x)) K k hKBound hOperatorOp).
  have hProd : norm_class hNX (Op n n) A
      (fun x => J (T (K (projection_formula_operator (L x) (S x))))) k.
    exact (@norm_class_compose_on R X E (Hom Rn Rn) NX EN
      (@euclidean_operator_norm R n n) hNX (operator_algebra_norm_is_norm hNn hE)
      (Op n n) A U (fun x => K (projection_formula_operator (L x) (S x)))
      (fun y => J (T y)) k (fun x _ => hEmb x) hKE hJT).
  have hEq x : J (T (K (projection_formula_operator (L x) (S x)))) =
      (allard_projection_formula_inverse hA) x.
    have h1 := hTInv _ (hEmb x).
    have h2 : is_two_sided_algebra_inverse (K (projection_formula_operator (L x) (S x)))
        (K (@projection_formula_inverse R n p (L x) (S x) (@hA x))).
      split.
      - apply: hEInj.
        rewrite (operator_algebra_composition hE) (operator_algebra_identity hE) !hKRight.
        apply: hom_ext=> v.
        by rewrite hom_compE (@projection_formula_inverseKV R n p (L x) (S x) (@hA x) v) hom_of_linearE.
      - apply: hEInj.
        rewrite (operator_algebra_composition hE) (operator_algebra_identity hE) !hKRight.
        apply: hom_ext=> v.
        by rewrite hom_compE (@projection_formula_inverseK R n p (L x) (S x) (@hA x) v) hom_of_linearE.
    have he := @two_sided_algebra_inverse_unique R E (K (projection_formula_operator (L x) (S x)))
      (T (K (projection_formula_operator (L x) (S x))))
      (K (@projection_formula_inverse R n p (L x) (S x) (@hA x))) h1 h2.
    by rewrite he hKRight.
  exact (@norm_class_domain_agreement R X (Hom Rn Rn) NX
    (@euclidean_operator_norm R n n) hNX (Op n n) A
    (fun x => J (T (K (projection_formula_operator (L x) (S x)))))
    (fun x => (allard_projection_formula_inverse hA) x) k (fun x _ => hEq x) hProd).
have hGI : norm_class hNX (HOp n n) A
    (fun x => (allard_projection_formula_inverse hA) x) k.
  exact: ((@euclidean_operator_inner_norm_class R X NX hNX d b hb n n A
    (fun x => (allard_projection_formula_inverse hA) x) k).1 hG).
have hInvLa : norm_class hNX (HOp p n) A
    (fun x => hom_comp ((allard_projection_formula_inverse hA) x)
      (euclidean_rectangular_adjoint (L x))) k.
  exact: (euclidean_hom_composition_norm_class hGI hLa).
have hSInvLa : norm_class hNX (HOp p n) A
    (fun x => hom_comp (S x) (hom_comp
      ((allard_projection_formula_inverse hA) x)
      (euclidean_rectangular_adjoint (L x)))) k.
  exact: (euclidean_hom_composition_norm_class hS hInvLa).
exact: (euclidean_hom_composition_norm_class hL hSInvLa).
Qed.

End ProjectionSmooth.

Section ProjectionSmoothAllOrders.
Variable R : realType.
Variable X : lmodType R.
Variables (NX : X -> R) (hNX : is_real_norm NX).
Variables (d : nat) (b : 'I_d -> X) (hb : is_basis b).
Variables n p : nat.
Local Notation Rn := (R_n R n).
Local Notation Rp := (R_n R p).
Local Notation HOp q r := (inner_norm_real_norm (@euclidean_hom_inner_productP R q r)).
Variables (A : set X) (L : X -> Hom Rn Rp) (S : X -> Hom Rn Rn).
Hypothesis hA : forall x, injective (projection_formula_operator (L x) (S x)).

(** Source for [projection_formula_norm_class_all_orders]: the same
    projection formula has every finite class. *)
Theorem projection_formula_norm_class_all_orders :
  norm_class_all_orders hNX (HOp n p) A L ->
  norm_class_all_orders hNX (HOp n n) A S ->
  norm_class_all_orders hNX (HOp p p) A
    (fun x => (allard_projection_formula_map hA) x).
Proof.
move=> hL hS j.
exact: (@projection_formula_norm_class R X NX hNX d b hb n p j A L S hA (hL j) (hS j)).
Qed.

End ProjectionSmoothAllOrders.

Section RawDerivativeField.
Variable R : realType.
Variables m n : nat.
Local Notation Em := (R_n R m).
Local Notation En := (R_n R n).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nn := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNm := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNn := (inner_norm_real_norm (@euclidean_inner_productP R n)).

(** Source for [smooth_euclidean_raw_differential]: one fixed raw Hom
    representative of the first differential has every finite class. Its
    values are actual ordinary derivatives, not merely abstract one-linear
    representatives. *)
Theorem smooth_euclidean_raw_differential (A : set Em) (f : Em -> En) :
  norm_class_all_orders hNm hNn A f ->
  exists D : Em -> Hom Em En,
  norm_class_all_orders hNm (@euclidean_operator_norm_is_norm R m n) A D /\
  forall a, A a -> has_norm_differential Nm Nn A f a (D a).
Proof.
move=> hf.
pose Z := fun j => @ContinuousMultilinear.space R j Em En Nm Nn hNm hNn.
pose ev := fun j => @ContinuousMultilinear.evaluation R j Em En Nm Nn hNm hNn.
pose ZN := fun j => @ContinuousMultilinear.norm R j Em En Nm Nn hNm hNn.
pose hZ := fun j => @ContinuousMultilinear.laws R j Em En Nm Nn hNm hNn.
pose hZN1 := continuous_multilinear_norm_is_norm hNn (hZ 1%N).
have [D hD] := @norm_smooth_fields_exist R Em En Nm Nn hNm hNn A f hf.
pose Raw := fun a => @continuous_multilinear_one_operator R Em En (Z 1%N)
  Nm Nn (@ev 1%N) (@ZN 1%N) (hZ 1%N) (D 1%N a).
have hRaw a (ha : A a) : has_norm_differential Nm Nn A f a (Raw a).
  exact: ((@norm_higher_differential_first R Em En Nm Nn hNm hNn Z ev ZN hZ
    A f a (D 1%N a)).1 ((hD 1%N).1 a ha)).
pose W := fun j => @ContinuousMultilinear.space R j Em (Z 1%N) Nm (@ZN 1%N)
  hNm hZN1.
pose ew := fun j => @ContinuousMultilinear.evaluation R j Em (Z 1%N)
  Nm (@ZN 1%N) hNm hZN1.
pose WN := fun j => @ContinuousMultilinear.norm R j Em (Z 1%N)
  Nm (@ZN 1%N) hNm hZN1.
pose hw := fun j => @ContinuousMultilinear.laws R j Em (Z 1%N)
  Nm (@ZN 1%N) hNm hZN1.
have hEval : norm_bounded_linear (@ZN 1%N) (@euclidean_operator_norm R m n)
    (@continuous_multilinear_one_evaluation R Em En (Z 1%N) Nm Nn
      (@ev 1%N) (@ZN 1%N) (hZ 1%N)).
  exists 1; split; first exact: ler01.
  move=> z; rewrite mul1r; apply: hom_operator_norm_least.
  - exact: (norm_operator_nonnegative
      (continuous_multilinear_one_norm_laws (hZ 1%N) z)).
  - move=> v; exact: (norm_operator_bound
      (continuous_multilinear_one_norm_laws (hZ 1%N) z) v).
have hDk k : norm_class hNm hZN1 A (D 1%N) k.
  exact: (@norm_class_higher_derivative_field R 1%N k Em En Nm Nn hNm hNn
    Z ev ZN hZ W ew WN hw A f (D 1%N) (hf (1+k)%N) ((hD 1%N).1)).
have hRawClass k : norm_class hNm (@euclidean_operator_norm_is_norm R m n) A Raw k.
  exact: (@norm_class_postcompose_linear R Em (Z 1%N) (Hom Em En) Nm (@ZN 1%N)
    (@euclidean_operator_norm R m n) hNm hZN1
    (@euclidean_operator_norm_is_norm R m n) A (D 1%N)
    (@continuous_multilinear_one_evaluation R Em En (Z 1%N) Nm Nn
      (@ev 1%N) (@ZN 1%N) (hZ 1%N)) k hEval (hDk k)).
exists Raw; split; first exact: hRawClass; exact: hRaw.
Qed.

End RawDerivativeField.

Section ChartProjectors.
Variable R : realType.
Variables n m : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).

(** Source for [allard_chart_tangent_projector_smooth]: blueprint
    new:charts, the formula π_Tan(M,x) = L(x) ∘ (L(x)^* ∘ L(x))^{-1} ∘
    L(x)^* with L(x) = Dφ(ψ(x)) for x ∈ W ∩ M, and the smoothness of
    [M ∋ x ↦ π_Tan(M,x)]. The map P is the case S = 1 of the projection
    formula along [x ↦ Dφ(ψ(x))]; it is of class ∞ on R^n, and at
    x ∈ W ∩ M it is the orthogonal projection of rank m onto Tan(M,x). *)
Theorem allard_chart_tangent_projector_smooth
    (M : set (E n)) (a : E n) (W : set (E n))
    (psi : E n -> E m) (phi : E m -> E n) :
  is_allard_chart M a W psi phi ->
  exists (Dphi : E m -> Hom (E m) (E n)) (P : E n -> Hom (E n) (E n)),
  [/\ forall u, has_norm_differential (N m) (N n) setT phi u (Dphi u),
    norm_class_all_orders (hN n)
      (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)) setT P &
    forall x, M x -> W x ->
    [/\ is_orthogonal_projector (@euclidean_inner_productP R n)
          (@coordinate_basisP R n) m (P x),
      forall y, (exists z, P x z = y) <-> norm_tangent_cone (N n) M x y &
      exists Q : Hom (E m) (E m),
      [/\ hom_comp Q (hom_comp (euclidean_rectangular_adjoint (Dphi (psi x)))
            (Dphi (psi x))) = hom_of_linear (linear_id (E m)),
        hom_comp (hom_comp (euclidean_rectangular_adjoint (Dphi (psi x)))
            (Dphi (psi x))) Q = hom_of_linear (linear_id (E m)) &
        P x = hom_comp (Dphi (psi x))
            (hom_comp Q (euclidean_rectangular_adjoint (Dphi (psi x))))]]].
Proof.
move=> hC.
have [Dphi [hDphiClass hDphi]] :=
  @smooth_euclidean_raw_differential R m n setT phi
    (allard_chart_phi_smooth hC).
have hDphiField : is_norm_class_one_field (N m) (N n) setT phi Dphi.
  apply: (@norm_class_one_actual_field R (E m) (E n) (N m) (N n) (hN m) (hN n)
    setT phi Dphi).
  - exact: (norm_class_firstP (hN m) (hN n) setT phi).1
      (allard_chart_phi_smooth hC 1%N).
  - move=> x _; exact: (hDphi x Logic.I).
have [Dpsi hDpsi] := (norm_class_firstP (hN n) (hN m) setT psi).1
  (allard_chart_psi_smooth hC 1%N).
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
have hLeft x : cancel (Dphi (psi x)) (Dpsi (phi (psi x))).
  move=> v; have hv := congr1 (fun L : Hom (E m) (E m) => L v)
    (@allard_chart_differential_inverse R n m M a W psi phi Dpsi Dphi
      hC hDpsi hDphiField (psi x)).
  by rewrite hom_compE hom_of_linearE /= in hv.
have hA x : injective (projection_formula_operator (Dphi (psi x)) I).
  apply: (projection_formula_operator_injective (Dphi (psi x)) hIdem hSymm).2.
  move=> v _ hv; by rewrite -(hLeft x v) hv linear0.
have hL k : norm_class (hN n) (@euclidean_operator_norm_is_norm R m n)
    setT (fun x => Dphi (psi x)) k.
  exact (@norm_class_compose_on R (E n) (E m) (Hom (E m) (E n)) (N n) (N m)
    (@euclidean_operator_norm R m n) (hN n) (hN m)
    (@euclidean_operator_norm_is_norm R m n) setT setT psi Dphi k (fun _ _ => Logic.I)
    (allard_chart_psi_smooth hC k) (hDphiClass k)).
have hLSmooth : norm_class_all_orders (hN n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R m n)) setT
    (fun x => Dphi (psi x)).
  move=> k; exact ((@euclidean_operator_inner_norm_class R (E n) (N n) (hN n) n
    (@coordinate_basis R n) (@coordinate_basisP R n) m n setT
    (fun x => Dphi (psi x)) k).1 (hL k)).
have hISmooth : norm_class_all_orders (hN n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R m m)) setT (fun _ => I).
  move=> k; exact (@norm_class_constant R (E n) (Hom (E m) (E m)) (N n)
    (inner_norm (@euclidean_hom_inner_productP R m m)) (hN n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R m m)) setT I k
    (fun x _ => @norm_full_domain_interior R (E n) (N n) x)).
have hSmooth : norm_class_all_orders (hN n)
    (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)) setT
    (fun x => (allard_projection_formula_map hA) x).
  exact (@projection_formula_norm_class_all_orders R (E n) (N n) (hN n) n
    (@coordinate_basis R n) (@coordinate_basisP R n) m n setT
    (fun x => Dphi (psi x)) (fun _ => I) hA hLSmooth hISmooth).
have hOpI x : projection_formula_operator (Dphi (psi x)) I =
    hom_comp (euclidean_rectangular_adjoint (Dphi (psi x))) (Dphi (psi x)).
  apply: hom_ext=> v; rewrite projection_formula_operatorE hom_compE.
  exact: addrK.
exists Dphi, (fun x => (allard_projection_formula_map hA) x); split.
- move=> u; exact: (hDphi u Logic.I).
- exact: hSmooth.
move=> x hMx hWx; split.
- exact: (@projection_formula_orthogonal_projector R m n m (Dphi (psi x)) I
    hIProjector (@hA x)).
- move=> y.
  rewrite (@allard_chart_tangent_range R n m M a W psi phi Dpsi Dphi hC hDpsi
    hDphiField x hMx hWx).
  rewrite (@projection_formula_map_image R m n (Dphi (psi x)) I (@hA x) hIdem y).
  split=> [[z <-]|[z _ <-]]; first by exists z.
  by exists z.
- exists (@projection_formula_inverse R m n (Dphi (psi x)) I (@hA x)); split.
  + rewrite -(hOpI x); apply: hom_ext=> v.
    by rewrite hom_compE (@projection_formula_inverseK R m n (Dphi (psi x)) I (@hA x) v).
  + rewrite -(hOpI x); apply: hom_ext=> v.
    by rewrite hom_compE (@projection_formula_inverseKV R m n (Dphi (psi x)) I (@hA x) v).
  + apply: hom_ext=> v.
    by rewrite /allard_projection_formula_map projection_formula_mapE !hom_compE.
Qed.

End ChartProjectors.
