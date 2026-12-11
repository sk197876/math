(** Federer (1969), 4.2.28, p. 433: "Next we consider an m dimensional
    analytic block B of any open subset U of W.  Choosing f_(m+1), ...,
    f_n, g according to the definition in 3.4.5 and letting
      xi = D^(n-m)(Df_(m+1) ^ ... ^ Df_n),   zeta = xi/|xi|
    we see that zeta | B is an m-vectorfield orienting B."
    The definition of 3.4.5, p. 321, is [is_functional_analytic_submanifold]
    (FunctionalAnalyticSubmanifoldUP.v); its equations and the cut-off
    function are named here through [is_functional_analytic_presentation].
    The field zeta | B is [analytic_block_field]: at b it is
    [analytic_block_zeta] of the family of differentials Df_i(b), given as
    any field D of differentials of the f_i on U (unique by 3.1.1, p. 209).
    The orientation conditions of 4.1.31, p. 389, are proved for every
    subset B of S that is relatively open in S, in particular for every
    analytic block (a component of S), and for positive m, as 4.1.31
    requires m > 0.  The tangent space is the kernel of the differentials
    (3.1.21, p. 234, regular fibres); continuity of zeta follows from the
    Hodge form of xi (1.7.8, p. 34) and continuity of the differentials. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialFiniteCalculus NormDifferentialLocal
  NormDifferentialDirectional NormFiniteLinearBound NormClassOneUP
  NormClassOneRestriction NormRegularity NormAnalyticUP NormAnalyticLocal
  NormBoundedLinearTopology NormClassZeroNonzeroLocus NormOpenDomainLaws
  NormClassZeroTopology ScalarNormExtendedEmbedding NormMetricScaleContinuity
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates FiniteIndependence
  EuclideanInnerProduct CoordinateProjection EuclideanCoordinateTopology
  LinearRankUP LinearRankAtLeast LinearSurjectiveRank RankThresholdOpen
  NormRankZero ConstantRankTheorem ConstantRankFibreTangent TangentConeUP
  EuclideanScalarAssemblyAnalytic IndependentCoordinateSurjection
  CriticalFieldVectorContinuity FunctionalAnalyticSubmanifoldUP
  ExteriorGrading FiniteExteriorPowers ExteriorHomogeneousProducts ExteriorNorm
  ExteriorNormNaturality ExteriorFrameUnitNorm InnerExteriorPositivity
  ExteriorProductContinuity HodgeMaps HodgeIsometry AssociatedSubspace
  InnerUnitNormalization OrthonormalFamilies CurrentCoefficientNorms
  CurrentVectorSpaces
  FiniteNormEquivalence HomeomorphismUP IsotropyGroupTopology
  SubmanifoldOrientationUP AnalyticChainOrientationAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports ArrowAsProduct.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [analytic_block_regular_fibre_tangent]: supporting lemma
    for Federer 4.2.28, p. 433 ("zeta | B is an m-vectorfield orienting
    B"): on an open set A, the tangent cone of a regular fibre of a class 1
    map at b is the kernel of the differential (3.1.21, p. 234; the copy of
    [regular_fibre_tangent], 3.2.28(1), p. 263, on an open domain). *)
Lemma analytic_block_regular_fibre_tangent (R : realType) N k
    (A : set (R_n R N)) (F : R_n R N -> R_n R k)
    (DF : R_n R N -> Hom (R_n R N) (R_n R k)) b :
  is_norm_class_one_field (inner_norm (@euclidean_inner_productP R N))
    (inner_norm (@euclidean_inner_productP R k)) A F DF ->
  (forall x, A x ->
    norm_domain_interior (inner_norm (@euclidean_inner_productP R N)) A x) ->
  A b -> (forall y, exists x, DF b x = y) ->
  norm_tangent_cone (inner_norm (@euclidean_inner_productP R N))
    [set x | A x /\ F x = F b] b = [set w | DF b w = 0].
Proof.
move=> hD hA hb hSurj.
have hThreshold := @linear_surjective_rank_at_least R (R_n R N) (R_n R k) k
  (@coordinate_basis R k) (@coordinate_basisP R k) (DF b) hSurj.
have hRank := @linear_rank_from_full_threshold R (R_n R N) (R_n R k) k
  (@coordinate_basis R k) (@coordinate_basisP R k) (DF b) hThreshold.
have hkN := @linear_rank_domain_bound R (R_n R N) (R_n R k) (DF b) N
  (@coordinate_basis R N) (@coordinate_basisP R N) k hRank.
have [l hN] : exists l, N = (k + l)%N by exists (N - k)%N; rewrite subnKC.
subst N.
pose X := R_n R (k + l); pose Y := R_n R k.
pose NX := inner_norm (@euclidean_inner_productP R (k + l)).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R (k + l)).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R k).
have hInterior := @rank_threshold_interior R X Y NX
  (@euclidean_inner_product R (k + l)) (@euclidean_inner_product R k)
  (@euclidean_inner_productP R (k + l)) (@euclidean_inner_productP R k)
  (k + l) (@coordinate_basis R (k + l)) (@coordinate_basisP R (k + l)) erefl
  A DF hA (norm_class_one_continuity hD) b k hb hThreshold.
have hGeneric : norm_generic_rank NX A DF b k.
  have [r [hr hBall]] := hInterior.
  exists r; split=> // h hh; split; first exact: (hBall h hh).1.
  exact: (@linear_rank_from_full_threshold R X Y k
    (@coordinate_basis R k) (@coordinate_basisP R k) (DF (b + h))
    (hBall h hh).2).
have hClass : norm_class hNX hNY A F 1%N.
  by apply: (@norm_class_firstP R X Y NX _ hNX hNY A F).2; exists DF.
have [U [e [p [j [g [G [psi hC]]]]]]] :=
  @federer_3_1_18 R k l k A F DF b 1%N (leqnn 1) hClass hD hGeneric.
exact: (@constant_rank_fibre_tangent R k l k A U F DF b e p j g G psi hC hD).
Qed.

Section AnalyticBlockOrientationField.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Hypothesis hmn : (m <= n)%N.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hip).
Local Notation hNX := (inner_norm_real_norm hip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation vol := (e_lambda e (ord_tuple n)).
Local Notation q := (n - m)%N.
Local Notation hq := (leq_subr m n).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation analytic U f :=
  (@norm_analytic R X R^o NX NS hNX hNS U f).

(** Source for [is_functional_analytic_presentation]: Federer 3.4.5,
    p. 321, as used in 4.2.28, p. 433, "Choosing f_(m+1), ..., f_n, g
    according to the definition in 3.4.5": the body of
    [is_functional_analytic_submanifold] with its equations f and cut-off
    function g named (definition). *)
Definition is_functional_analytic_presentation (U S : set X)
    (f : 'I_q -> X -> R) (g : X -> R) : Prop :=
  (m <= n)%N /\ @open XT U /\
  (forall i, analytic U (f i)) /\ analytic U g /\
  (forall x, S x <-> U x /\ (forall i, f i x = 0) /\ g x <> 0) /\
  forall x, S x -> exists D : 'I_q -> Hom X R^o,
    (forall i, has_norm_differential NX NS U (f i) x (D i)) /\
    finite_independent D.

(** Source for [functional_analytic_presentation_exists]: Federer 3.4.5,
    p. 321: S is an m dimensional functional analytic submanifold of U if
    and only if suitable f_(m+1), ..., f_n, g exist (direct reformulation
    of the definition). *)
Lemma functional_analytic_presentation_exists (U S : set X) :
  @is_functional_analytic_submanifold R n m U S <->
  exists f g, is_functional_analytic_presentation U S f g.
Proof.
split=> [[hmn' [hU [f [g hfg]]]]|[f [g [hmn' [hU hfg]]]]].
  by exists f, g.
by split=> //; split=> //; exists f, g.
Qed.

(** Source for [analytic_block_field]: Federer 4.2.28, p. 433, "zeta | B",
    with zeta = xi/|xi| and xi = D^(n-m)(Df_(m+1) ^ ... ^ Df_n), where D(x)
    is the family of differentials Df_(m+1)(x), ..., Df_n(x) (definition;
    a field on B in the sense of 4.1.31, p. 389). *)
Definition analytic_block_field (D : X -> 'I_q -> Hom X R^o) (B : set X)
    (b : set_type (B : set XT)) : VT :=
  analytic_block_zeta h2 hmn (D (set_val b)).

(** Source for [analytic_block_gradient]: supporting definition for
    Federer 4.2.28, p. 433: the vector polar to a covector L of R^n
    (1.7.1, p. 27), with coordinates L(e_j). *)
Definition analytic_block_gradient (L : Hom X R^o) : X :=
  [ffun j => L (e j)].

(** Source for [analytic_block_gradientP]: supporting lemma for Federer
    4.2.28, p. 433: L(v) = v . grad L (1.7.1, p. 27). *)
Lemma analytic_block_gradientP (L : Hom X R^o) v :
  L v = ip v (analytic_block_gradient L).
Proof.
rewrite -{1}(euclidean_coordinate_expansion v) linear_sum /=.
rewrite /euclidean_inner_product; apply: eq_bigr=> j _.
by rewrite linearZ /analytic_block_gradient ffunE.
Qed.

Variables (U S : set X) (f : 'I_q -> X -> R) (g : X -> R).
Hypothesis hP : is_functional_analytic_presentation U S f g.
Variable D : X -> 'I_q -> Hom X R^o.
Hypothesis hD : forall x, U x -> forall i,
  has_norm_differential NX NS U (f i) x (D x i).

(** Source for [analytic_block_open_interior]: supporting lemma for
    Federer 4.2.28, p. 433: U is open (3.4.5, p. 321). *)
Lemma analytic_block_open_interior x : U x -> norm_domain_interior NX U x.
Proof.
move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX U x).2.
by move: hP.2.1; rewrite openE=> h; exact: h x hx.
Qed.

(** Source for [analytic_block_independent]: Federer 4.2.28, p. 433,
    with 3.4.5, p. 321: "Df_(m+1)(x), ..., Df_n(x) are linearly
    independent for x in S" for the given differentials, by uniqueness of
    the differential (3.1.1, p. 209). *)
Lemma analytic_block_independent x : S x -> finite_independent (D x).
Proof.
move=> hx; have hxU := ((hP.2.2.2.2.1 x).1 hx).1.
have [E [hE hEI]] := hP.2.2.2.2.2 x hx.
have -> : D x = E; last exact: hEI.
apply: funext=> i.
exact: (norm_differential_unique hNX hNS (hD hxU i) (hE i)).
Qed.

(** Source for [analytic_block_assembly_differential]: supporting lemma
    for Federer 4.2.28, p. 433: the i-th coordinate of the differential of
    F = (f_(m+1), ..., f_n) is Df_i (3.1.1, p. 209, uniqueness of
    differentials). *)
Lemma analytic_block_assembly_differential
    (DF : X -> Hom X (R_n R q)) x :
  is_norm_class_one_field NX (inner_norm (@euclidean_inner_productP R q)) U
    (fun y => [ffun i => f i y]) DF -> U x ->
  forall v i, DF x v i = D x i v.
Proof.
move=> hDF hx v i.
pose Y := R_n R q.
pose NY := inner_norm (@euclidean_inner_productP R q).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R q).
have hLinear : linear (fun y : Y => (y i : R^o)).
  by move=> a y z; rewrite !ffunE.
pose w := @HomMap R Y R^o (fun y => (y i : R^o)) (introT (asboolP _) hLinear).
have hBound := @norm_finite_linear_bounded R Y R^o NY NS hNY hNS q
  (@coordinate_basis R q) (@coordinate_basisP R q) w.
have hComposite := @norm_differential_postcompose R X Y R^o NX NY NS hNX U
  (fun y => [ffun i => f i y]) x (DF x) w (norm_class_one_differential hDF hx)
  hBound.
have hScalar : has_norm_differential NX NS U (f i) x (hom_comp w (DF x)).
  apply: (@norm_differential_domain_agreement R X R^o NX NS hNX U
    (fun y => w [ffun i => f i y]) (f i) x (hom_comp w (DF x)) _ hComposite).
  by move=> y _; change ([ffun j => f j y] i = f i y); rewrite ffunE.
have hSame := norm_differential_unique hNX hNS hScalar (hD hx i).
by have := congr1 (fun L : Hom X R^o => L v) hSame.
Qed.

(** Source for [analytic_block_tangent]: Federer 4.2.28, p. 433, part of
    "zeta | B is an m-vectorfield orienting B": for B relatively open in
    S and b in B, Tan(B, b) is the common kernel of Df_(m+1)(b), ...,
    Df_n(b) (regular fibre, 3.1.21, p. 234). *)
Lemma analytic_block_tangent (B O : set X) b :
  @open XT O -> B = S `&` O -> B b ->
  norm_tangent_cone NX B b = [set v | forall i, D b i v = 0].
Proof.
move=> hO hB hb.
have [hbS hbO] : S b /\ O b by rewrite hB in hb.
have [hbU [hbf hbg]] := (hP.2.2.2.2.1 b).1 hbS.
pose Y := R_n R q.
pose NY := inner_norm (@euclidean_inner_productP R q).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R q).
pose F : X -> Y := fun x => [ffun i => f i x].
have hOpen x (hx : U x) : norm_domain_interior NX U x.
  exact: analytic_block_open_interior.
have hAnalytic := @euclidean_scalar_assembly_analytic R X NX hNX U q f hOpen
  hP.2.2.1.
have [DF hDF] := (norm_class_firstP hNX hNY U F).1
  (norm_analytic_class_all_orders hAnalytic 1%N).
have hNonzero := @norm_class_zero_nonzero_locus_open R X R^o NX NS hNX hNS U g
  (norm_class_continuous (norm_analytic_class_all_orders hP.2.2.2.1 0%N)).
pose A : set X := [set x | (U x /\ g x != 0) /\ O x].
have hAOpen : @open XT A by exact: openI.
have hAint x (hx : A x) : norm_domain_interior NX A x.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX A x).2.
  by move: hAOpen; rewrite openE=> h; exact: h x hx.
have hDA := @norm_class_one_field_open_restriction R X Y NX NY U A F DF
  (fun x hx => hx.1.1) hAint hDF.
have hbA : A b by split=> //; split=> //; apply/eqP.
have hSurj : forall y, exists x, DF b x = y.
  apply: (@independent_coordinate_surjection R X q (D b) (DF b)
    (analytic_block_independent hbS))=> v i.
  exact: analytic_block_assembly_differential.
have hT := @analytic_block_regular_fibre_tangent R n q A F DF b hDA hAint hbA
  hSurj.
have hSet : B = [set x | A x /\ F x = F b].
  rewrite hB; apply/seteqP; split=> x.
  - move=> [hxS hxO]; have [hxU [hxf hxg]] := (hP.2.2.2.2.1 x).1 hxS.
    split; first by split=> //; split=> //; apply/eqP.
    by apply/ffunP=> i; rewrite !ffunE hxf hbf.
  - move=> [[[hxU hxg] hxO] hFx]; split=> //.
    apply/(hP.2.2.2.2.1 x).2; split=> //; split; last exact/eqP.
    by move=> i; have := congr1 (fun y : Y => y i) hFx; rewrite !ffunE hbf.
rewrite hSet hT; apply/seteqP; split=> v.
- move=> hv i; rewrite -(analytic_block_assembly_differential hDF hbU v i).
  by rewrite /= in hv; rewrite hv ffunE.
- move=> hv; apply/ffunP=> i.
  by rewrite ffunE (analytic_block_assembly_differential hDF hbU) hv.
Qed.

(** Source for [analytic_block_coordinate_continuous]: supporting lemma
    for Federer 4.2.28, p. 433: the coordinates Df_i(x)(e_j) of the
    differentials depend continuously on x in U (the f_i are analytic,
    hence of class 1, 3.1.1, p. 210). *)
Lemma analytic_block_coordinate_continuous i j x : U x ->
  {for (x : XT), continuous (fun y : XT => (D y i (e j) : R^o))}.
Proof.
move=> hx.
have hOpen y (hy : U y) : norm_domain_interior NX U y.
  exact: analytic_block_open_interior.
have [Di hDi] := (norm_class_firstP hNX hNS U (f i)).1
  (norm_analytic_class_all_orders (hP.2.2.1 i) 1%N).
have hZ := @critical_derivative_vector_class_zero R X R^o NX NS hNX U (f i)
  Di (e j) hDi.
have hSame y : U y -> Di y (e j) = D y i (e j).
  move=> hy; by rewrite (norm_differential_unique hNX hNS
    (norm_class_one_differential hDi hy) (hD hy i)).
have hZD : norm_class_zero NX NS U (fun y => D y i (e j)).
  move=> a ha; have [hInt hCont] := hZ a ha; split=> // eps heps.
  have [d [hd hNear]] := hCont eps heps.
  exists d; split=> // h hah hh.
  by rewrite -!hSame //; exact: hNear.
have hAt := @norm_class_zero_continuous_at R X R^o NX NS hNX hNS U
  (fun y => D y i (e j)) x hZD hx.
exact: (cvg_trans hAt
  (@scalar_norm_real_identity_continuous R (D x i (e j)))).
Qed.
Local Notation M := (inner_metric_space hip).
Local Notation hE k := (@exterior_inner_productP R h2 X ip hip k).
Local Notation word u := (@e_lambda R _ X u q (ord_tuple q)).
Local Notation hodgeJ := (fun y : exterior_power X q =>
  exterior_reindex (subKn hmn) (hodge_vector h2 hip vol hq y)).

(** Source for [analytic_block_hodge_continuous]: supporting lemma for
    Federer 4.2.28, p. 433: the map y -> *y from (n-m)-vectors to
    m-vectors is a linear isometry (1.7.8, p. 34), hence continuous. *)
Lemma analytic_block_hodge_continuous :
  continuous (fun y : inner_metric_space (hE q) =>
    (hodgeJ y : inner_metric_space (hE m))).
Proof.
apply: (@metric_fixed_lipschitz_continuous R _ _ _ 1 ler01)=> x y.
change (inner_norm (hE m) (hodgeJ x - hodgeJ y) <=
  1 * inner_norm (hE q) (x - y)).
rewrite mul1r -!linearB /=.
change (exterior_norm h2 hip (exterior_reindex (subKn hmn)
  (hodge_vector h2 hip vol hq (x - y))) <= exterior_norm h2 hip (x - y)).
rewrite exterior_norm_reindex (@hodge_vector_norm R h2 X ip hip n e he vol
  (@euclidean_top_product_unit_norm R h2 n)).
exact: lexx.
Qed.

(** Source for [analytic_block_normalised_continuous]: supporting lemma
    for Federer 4.2.28, p. 433: the map w -> *(w_1 ^ ... ^ w_(n-m))
    normalised to length one is continuous at every w with nonzero value
    (1.8.1, p. 38, continuity of exterior products; 1.7.8, p. 34), with
    values in the coefficient topology of 4.1.31, p. 389. *)
Lemma analytic_block_normalised_continuous (w : 'I_q -> M) :
  hodgeJ (word w) != 0 ->
  {for w, continuous (fun u : 'I_q -> M =>
    (inner_unit_normalization (hE m) (hodgeJ (word u)) :
      VT))}.
Proof.
move=> hw.
have ho : orthonormal_family ip e.
  by move=> i j; rewrite euclidean_inner_basis /coordinate_basis ffunE eq_sym.
have hProd := @exterior_product_continuous_orthonormal R h2 X ip hip n e he ho
  q w.
have hJ := @analytic_block_hodge_continuous (word w).
pose EI := inner_metric_space (hE m).
have [d [b hb]] := @current_vector_finite_basis R h2 n m.
have hIdentity : continuous (fun v : EI => (v : VT)).
  exact: (homeomorphism_continuous (@finite_norm_inner_homeomorphism R
    (exterior_power X m) _ (hE m) d b hb (@current_vector_mass R h2 n m)
    (@current_vector_mass_real_norm R h2 n m))).
have hNorm : continuous (fun v : EI => (inner_norm (hE m) v : R^o)).
  have -> : (fun v : EI => (inner_norm (hE m) v : R^o)) = (fun v => `|v|).
    by apply: funext=> v; rewrite inner_norm_topologyE.
  exact: norm_continuous.
pose y := hodgeJ (word w).
have hNormNonzero : inner_norm (hE m) y != 0 by rewrite inner_norm_eq0.
have hNormalise : {for (y : EI), continuous
    (fun v : EI => (inner_unit_normalization (hE m) v : EI))}.
  apply: continuousZ; last by move=> V hV; exact: hV.
  exact: (continuousV hNormNonzero (hNorm y)).
exact: continuous_comp (continuous_comp (continuous_comp hProd hJ)
  hNormalise) (hIdentity _).
Qed.
(** Source for [analytic_block_field_orienting]: Federer 4.2.28, p. 433,
    "zeta | B is an m-vectorfield orienting B" (4.1.31, p. 389: continuous,
    simple, of length one, with Tan(B, b) associated with zeta(b)), for
    m > 0 and every B relatively open in S, in particular for every
    analytic block of U (a component of S, 3.4.5, p. 321). *)
Theorem analytic_block_field_orienting (B O : set X) :
  (0 < m)%N -> @open XT O -> B = S `&` O ->
  @is_submanifold_orienting_field R h2 n m B (@analytic_block_field D B).
Proof.
move=> hm hO hB.
have hBS x : B x -> S x by rewrite hB=> -[].
have hBU x (hx : B x) : U x := ((hP.2.2.2.2.1 x).1 (hBS x hx)).1.
pose u (y : X) : 'I_q -> M := fun i => analytic_block_gradient (D y i).
have hXi y : analytic_block_xi h2 hmn (D y) = hodgeJ (word (u y)).
  by apply: analytic_block_xi_hodge=> i v; exact: analytic_block_gradientP.
have hField : @analytic_block_field D B = (fun b =>
    (inner_unit_normalization (hE m) (hodgeJ (word (u (set_val b)))) : VT)).
  by apply: funext=> b; rewrite /analytic_block_field /analytic_block_zeta
    hXi.
constructor.
- rewrite hField=> b.
  have hcoord i : continuous (fun c : set_type (B : set XT) =>
      (u (set_val c) i : M)).
    apply: euclidean_map_continuous=> j c.
    have hj := @analytic_block_coordinate_continuous i j (set_val c)
      (hBU _ (set_valP c)).
    have -> : (fun c0 : set_type (B : set XT) => (u (set_val c0) i j : R^o))
        = (fun c0 => D (set_val c0) i (e j)).
      by apply: funext=> c0; rewrite /u /analytic_block_gradient ffunE.
    exact: (continuous_comp (@set_type_val_continuous XT B c) hj).
  have hu := @coordinate_family_continuous (set_type (B : set XT))
    (Equality.clone 'I_q _) (fun _ => M) (fun i c => u (set_val c) i) hcoord.
  have hNZ : hodgeJ (word (u (set_val b))) != 0.
    rewrite -hXi; apply: analytic_block_xi_nonzero.
    exact: analytic_block_independent (hBS _ (set_valP b)).
  exact: (continuous_comp (hu b)
    (@analytic_block_normalised_continuous (u (set_val b)) hNZ)).
- move=> b; apply: analytic_block_zeta_simple hm _.
  exact: analytic_block_independent (hBS _ (set_valP b)).
- move=> b; apply: analytic_block_zeta_unit.
  exact: analytic_block_independent (hBS _ (set_valP b)).
- move=> b; rewrite (analytic_block_tangent hO hB (set_valP b)).
  have hI := analytic_block_independent (hBS _ (set_valP b)).
  apply/seteqP; split=> v hv.
  + exact/(analytic_block_zeta_associated h2 hmn v hI).
  + exact/(analytic_block_zeta_associated h2 hmn v hI).
Qed.
End AnalyticBlockOrientationField.
