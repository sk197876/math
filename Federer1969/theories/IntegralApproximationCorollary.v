(** Federer (1969), 4.2.21, p. 418 (Corollary): the proof.
    "Assuming {x: dist(x, spt T) <= eps} c K, and letting h be the affine
    homotopy from 1_(R^n) to f, we find that
      N(P) <= N(f# T) + eps <= (1 + eps)^m N(T) + eps,
      P - T = P - f# T + d h#([0,1] x T) + h#([0,1] x dT),
      F_K(P - T) <= eps + eps (1 + eps)^m N(T)."
    Here P and f are those of 4.2.20 ([federer_4_2_20],
    IntegralApproximationTheorem.v) for T and eps.  The statement is
    [integral_approximation_4_2_21_statement]
    (IntegralApproximationStatement.v).  The homotopy formula, the mass
    and the support of h#([0,1] x T) are those of 4.1.9, p. 363, and
    4.1.14, pp. 371-372, for the affine homotopy h(t, x) = (1 - t) x +
    t f(x), whose derivative is bounded by Lip(f) <= 1 + eps.
    The number eps is chosen with eps <= 1, with every point of
    {x : dist(x, spt T) <= eps} an interior point of K (the support
    condition of R_(m,K)(R^n) in the formal library, see
    [rectifiable_current_interior_index]) and with
    eps ((1 + 2^m) N(T) + 1) <= rho; then the last two displayed
    estimates give F_K(P - T) <= rho and N(P) <= N(T) + rho.
    The same proof gives M(P) <= M(f# T) + eps <= (1 + eps)^m M(T) + eps,
    hence M(P) <= M(T) + rho; this is [integral_approximation_mass_corollary],
    which 4.2.22, p. 418, uses. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP NormOpenDomainLaws NormRegularity NormClassOneUP
  NormClassZeroArithmetic NormDifferentialLipschitzBound HomSpaceTopology
  EuclideanHomOperator InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP
  TopologicalGroupUP SmoothCompactSet MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentFiniteMassLinearBound CurrentIntegrationCriterion
  NormalisedCurrentSealed FlatCurrentsUP FlatCurrentFinite
  CurrentLocallyFlatBoundary NormalCurrentsUP NormalCurrentBoundary
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions
  IntegralCurrentUnionInclusions IntegralCurrentUnionGroups
  PolyhedralCurrentUnion RectifiableZeroPolyhedral
  RectifiableCurrentWitnesses IntegralFlatSizeUP IntegralFlatSizeSealed
  VectorSetSum EuclideanClosedSupportTube CurrentCompactClosedTubeInside
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatIdentityPushforward
  CurrentLipschitzAffineChainSealed CurrentLipschitzAffineChainMass
  CurrentLipschitzAffineChainSupport CurrentLipschitzAffineHomotopyFormula
  CurrentAffineSegmentHull CurrentAffineConstantWeightBound
  CurrentCompactMajorantApproximationUP
  AdmissibleDeformationChainRectifiableReduction
  AdmissibleDeformationIntervalProductRectifiable
  AdmissibleDeformationRectifiableIndex PolyhedralStraighteningZero
  PolyhedralStraighteningFinal PolyhedralStraighteningFamily
  PolyhedralStraighteningCovering IntegralApproximationStatement
  IntegralApproximationTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralApproximationEstimate.
Variable R : realType.

(** Source for [integral_approximation_corollary_estimate]: supporting
    lemma; the final estimates of Federer 4.2.21, p. 418,
    "F_K(P - T) <= eps + eps (1 + eps)^m N(T)" and
    "N(P) <= N(f# T) + eps <= (1 + eps)^m N(T) + eps", turned into the
    bounds by rho, with a = M(T), b = M(dT), d1 + d2 <= eps the two parts
    of N(P - f# T), L0 = (1 + eps)^(m-1), L1 = (1 + eps)^m and
    B = 2^m. *)
Lemma integral_approximation_corollary_estimate
    (a b B eps rho d1 d2 L0 L1 : R) :
  0 <= a -> 0 <= b -> 0 <= B -> 0 < eps -> eps <= 1 ->
  eps * ((1 + B) * (a + b) + 1) <= rho ->
  0 <= d1 -> 0 <= d2 -> d1 + d2 <= eps ->
  0 <= L0 -> L0 <= L1 -> L1 <= 1 + eps * B ->
  [/\ d1 + eps * L0 * b + eps * L1 * a <= rho,
    d1 + L1 * a + (d2 + L0 * b) <= a + b + rho &
    d1 + L1 * a <= a + rho].
Proof.
move=> ha hb hB he0 he1 hrho hd1 hd2 hd hL0 hL01 hL1.
pose W := (1 + B) * (a + b).
have heB : eps * B <= B.
  by rewrite -[X in _ <= X]mul1r; exact: ler_wpM2r.
have hL1B : L1 <= 1 + B by lra.
have hw : L0 * b + L1 * a <= W.
  have h1 : L0 * b <= L1 * b := ler_wpM2r hb hL01.
  have h2 : L1 * a <= (1 + B) * a := ler_wpM2r ha hL1B.
  have h3 : L1 * b <= (1 + B) * b := ler_wpM2r hb hL1B.
  by rewrite /W; lra.
have hq : eps * (L0 * b + L1 * a) <= eps * W := ler_wpM2l (ltW he0) hw.
have hBW0 : B * (a + b) <= W by rewrite /W; lra.
have hBW : eps * (B * (a + b)) <= eps * W := ler_wpM2l (ltW he0) hBW0.
have hrho' : eps * W + eps <= rho by rewrite /W; lra.
have hqa : L1 * a <= (1 + eps * B) * a := ler_wpM2r ha hL1.
have hqb : L0 * b <= (1 + eps * B) * b := ler_wpM2r hb (le_trans hL01 hL1).
have hBb : 0 <= eps * B * b.
  by apply: mulr_ge0=> //; apply: mulr_ge0=> //; lra.
clearbody W.
split; lra.
Qed.
End IntegralApproximationEstimate.

Section IntegralApproximationCorollary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation IntK K :=
  (norm_domain_interior NX (smooth_compact_carrier K)).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation flat p T := (@is_flat_current R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation rectifiable p T :=
  (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation Push p g hLoc T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n p Full Full hFull hFull g
    hImage hLoc T hT).
Local Notation Chain p f g hf hg T hT hB :=
  (@CurrentLipschitzAffineChain.value R h2 n n p Full Full hFull hFull f g
    hf hg T hT hB).

(** Source for [integral_approximation_interior_open]: supporting lemma
    for "spt T c Int K", Federer 4.2.21, p. 418: the set Int K of the
    interior points of K is open. *)
Lemma integral_approximation_interior_open (K : Index) (x : X) :
  IntK K x -> norm_domain_interior NX [set y | IntK K y] x.
Proof.
move=> [r [hr hK]].
have hr2 : 0 < r / 2 by apply: divr_gt0.
have er := splitr r.
exists (r / 2); split=> // h hh.
exists (r / 2); split=> // k hk.
rewrite -addrA; apply: hK.
apply: le_lt_trans (real_seminorm_triangle hNX.1 h k) _.
by clear -hh hk er; lra.
Qed.

(** Source for [integral_approximation_interior_tube]: supporting lemma
    for "Assuming {x: dist(x, spt T) <= eps} c K", Federer 4.2.21,
    p. 418: a compact set A of interior points of K has a closed tube
    {x : dist(x, A) <= delta}, delta > 0, of interior points of K
    (4.1.18, pp. 375-376). *)
Lemma integral_approximation_interior_tube (K : Index) (A : set X) :
  compact [set x : XT | A x] -> (forall x, A x -> IntK K x) ->
  exists delta : R, 0 < delta /\ forall y, tube A delta y -> IntK K y.
Proof.
move=> hA hInt.
pose J := @Build_smooth_compact_set R X NX hNX [set y | IntK K y] A hInt hA.
have [delta [hd hsub]] := @current_compact_closed_tube_inside_exists R n
  [set y | IntK K y] (@integral_approximation_interior_open K) J.
by exists delta; split=> // y hy; exact: hsub y hy.
Qed.

(** Source for [integral_approximation_majorant]: supporting lemma; a
    map g of class 1 with Lip(g) <= L has ||Dg(x)|| <= L for every x,
    the bound sigma = L of Federer 4.1.14, p. 371, used for f with
    Lip(f) <= 1 + eps and for 1_(R^n) in 4.2.21, p. 418. *)
Lemma integral_approximation_majorant (g : X -> X) (L : R) :
  norm_class hNX hNX Full g 1 -> 0 <= L ->
  (forall x y, NX (g x - g y) <= L * NX (x - y)) ->
  @is_current_ae_differential_majorant R n n Full g (fun _ => L).
Proof.
move=> hg hL hLip.
have [D hD] := (norm_class_firstP hNX hNX Full g).1 hg.
have hm := euclidean_lebesgue_is_measure R n.
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)).
move=> x _ _.
have hDx : has_norm_differential NX NX Full g x (D x) :=
  norm_class_one_differential hD Logic.I.
exists (D x); split=> //.
apply: hom_operator_norm_least=> // v.
exact: (norm_differential_global_lipschitz_bound hNX hNX hDx hLip v).
Qed.

(** Source for [integral_approximation_segment_tube]: supporting lemma;
    if |g(x) - x| <= e for x in R^n, then the segment from x to g(x)
    lies in {y : dist(y, A) <= e} for x in A; the support of the affine
    homotopy chain h#([0,1] x T) of Federer 4.1.14, p. 372, in 4.2.21,
    p. 418, with g = f and e = eps. *)
Lemma integral_approximation_segment_tube (g : X -> X) (A : set X) (e : R) :
  (forall x, NX (g x - x) <= e) ->
  forall t x, 0 <= t <= 1 -> A x -> tube A e ((1 - t) *: x + t *: g x).
Proof.
move=> hg t x /andP [ht0 ht1] hx.
have -> : (1 - t) *: x + t *: g x = x + t *: (g x - x).
  by rewrite scalerBl scale1r scalerBr addrA addrAC.
apply: vector_set_sum_contains; first exact: hx.
rewrite /= (real_seminorm_scale hNX.1) ger0_norm //.
have hw := hg x.
have hw0 := real_seminorm_nonnegative hNX.1 (g x - x).
move: (NX (g x - x)) hw hw0=> w hw hw0.
by clear -ht0 ht1 hw hw0; nra.
Qed.

(** Source for [integral_approximation_chain_tube]: supporting lemma;
    spt h#([0,1] x T) c {y : dist(y, spt T) <= e} for the affine
    homotopy h from 1_(R^n) to g with |g(x) - x| <= e, Federer 4.1.14,
    p. 372, as used for the support of P - T in 4.2.21, p. 418. *)
Lemma integral_approximation_chain_tube p (g : X -> X)
    (hidL : @is_locally_metric_lipschitz R XT XT Full (fun x : X => x))
    (hgL : @is_locally_metric_lipschitz R XT XT Full g)
    (T : C p) (hT : flat p T)
    (hB : forall t x, 0 <= t <= 1 -> spt p T x ->
      Full ((1 - t) *: x + t *: g x)) (e : R) :
  (forall x, NX (g x - x) <= e) ->
  spt p.+1 (Chain p (fun x : X => x) g hidL hgL T hT hB) `<=`
    tube (spt p T) e.
Proof.
move=> hg y hy.
have [t [x [ht [hx <-]]]] := @current_lipschitz_affine_chain_support R h2
  n n p Full Full hFull hFull (fun x : X => x) g hidL hgL T hT hB y hy.
exact: integral_approximation_segment_tube hg t x ht hx.
Qed.

(** Source for [integral_approximation_chain_mass]: supporting lemma;
    M(h#([0,1] x T)) <= ||T||(|g - f| sigma^p) <= e L^p M(T) for the
    affine homotopy h from f to g, Federer 4.1.14, p. 371, with the
    constant bound sigma = L of ||Df||, ||Dg|| and |g - f| <= e; used
    with f = 1_(R^n), g = f, L = 1 + eps, e = eps in 4.2.21, p. 418. *)
Lemma integral_approximation_chain_mass p (f g : X -> X)
    (hfL : @is_locally_metric_lipschitz R XT XT Full f)
    (hgL : @is_locally_metric_lipschitz R XT XT Full g)
    (T : C p) (hT : flat p T)
    (hB : forall t x, 0 <= t <= 1 -> spt p T x ->
      Full ((1 - t) *: f x + t *: g x)) (L e a : R) :
  @is_current_ae_differential_majorant R n n Full f (fun _ => L) ->
  @is_current_ae_differential_majorant R n n Full g (fun _ => L) ->
  0 <= L -> (forall x, NX (g x - f x) <= e) -> M p T = a%:E ->
  (M p.+1 (Chain p f g hfL hgL T hT hB) <= (e * L ^+ p * a)%:E)%E.
Proof.
move=> hfM hgM hL he hM.
have hSigma := @norm_class_zero_constant R X R^o NX (fun t : R^o => `|t|)
  (@scalar_absolute_value_norm R) Full L hFull.
have hFin : (M p T < +oo)%E by rewrite hM ltry.
have [hRep hMass] := @current_lipschitz_affine_chain_mass R h2 n n p Full
  Full hFull hFull f g hImage hImage hfL hgL (fun _ => L) hSigma hfM hgM T hT
  hFin hB.
apply: le_trans (hMass hRep) _.
apply: (@current_original_variation_bounded_integral R h2 n p Full hFull T
  hRep a (e * L ^+ p) _ hM)=> x _.
apply: ler_wpM2r; first exact: exprn_ge0.
exact: he.
Qed.

(** Source for [integral_approximation_support_add]: supporting lemma;
    spt(S + T) c spt S u spt T, Federer 4.1.7, p. 356. *)
Lemma integral_approximation_support_add p (S T : C p) (A : set X) :
  spt p S `<=` A -> spt p T `<=` A -> spt p (S + T) `<=` A.
Proof.
move=> hS hT x hx.
have e : S + T = 1 *: S + T by rewrite scale1r.
rewrite e in hx.
case: (@current_support_linear_union R h2 n p Full hFull 1 S T x hx)=> hy.
- exact: hS.
- exact: hT.
Qed.

(** Source for [integral_approximation_support_sub]: supporting lemma;
    spt(S - T) c spt S u spt T, Federer 4.1.7, p. 356. *)
Lemma integral_approximation_support_sub p (S T : C p) (A : set X) :
  spt p S `<=` A -> spt p T `<=` A -> spt p (S - T) `<=` A.
Proof.
move=> hS hT x hx.
have e : S - T = (-1) *: T + S by rewrite scaleN1r addrC.
rewrite e in hx.
case: (@current_support_linear_union R h2 n p Full hFull (-1) T S x hx)=> hy.
- exact: hT.
- exact: hS.
Qed.

(** Source for [integral_approximation_corollary_zero]: Federer 4.2.21,
    p. 418, in degree 0, with the mass estimate of its proof: P = T is in
    P_0(R^n) because I_0(R^n) = R_0(R^n) = P_0(R^n) (4.1.24, p. 381),
    and P - T = 0. *)
Lemma integral_approximation_corollary_zero (K : Index) (T : C 0)
    (rho : R) :
  integral 0 T -> 0 < rho ->
  exists P : C 0, [/\ integral_polyhedral 0 P, IFlat 0 K (P - T),
    forall hPT : IFlat 0 K (P - T), Size 0 K (P - T) hPT <= rho,
    (N 0 P <= N 0 T + rho%:E)%E & (M 0 P <= M 0 T + rho%:E)%E].
Proof.
move=> hI hrho.
have h0 : Rect 0 K (0 : C 0) :=
  @rectifiable_current_zero R h2 n 0%N Full hFull K.
have h1 : Rect 1 K (0 : C 1) :=
  @rectifiable_current_zero R h2 n 1%N Full hFull K.
have e0 : T - T = 0 + bd 0 (0 : C 1) by rewrite subrr linear0 addr0.
exists T; split.
- exact: (rectifiable_zero_polyhedral_union_iff T).1
    (integral_current_is_rectifiable hI).
- by exists 0, 0; split; [exact: h0 | split; [exact: h1 | exact: e0]].
- move=> hPT.
  have hLow := @integral_flat_size_lower R h2 n 0 Full hFull K (T - T)
    (Size 0 K (T - T) hPT)
    (@IntegralFlatSize.laws R h2 n 0 Full hFull K (T - T) hPT) 0 0 h0 h1
    e0.
  rewrite !current_mass_zero adde0 lee_fin in hLow.
  exact: le_trans hLow (ltW hrho).
- by apply: leeDl; rewrite lee_fin; exact: ltW.
- by apply: leeDl; rewrite lee_fin; exact: ltW.
Qed.

(** Source for [integral_approximation_corollary_positive]: Federer
    4.2.21, p. 418, in degree m = j + 1, with the mass estimate of its
    proof: "Assuming {x: dist(x, spt T) <= eps} c K, and letting h be the
    affine homotopy from 1_(R^n) to f, we find that N(P) <= N(f# T) + eps
    <= (1 + eps)^m N(T) + eps, P - T = P - f# T + d h#([0,1] x T) +
    h#([0,1] x dT), F_K(P - T) <= eps + eps (1 + eps)^m N(T)", where P
    and f are given by 4.2.20, p. 417, for T and eps. *)
Lemma integral_approximation_corollary_positive (j : nat) (K : Index)
    (T : C j.+1) (rho : R) :
  integral j.+1 T -> 0 < rho -> (forall x, spt j.+1 T x -> IntK K x) ->
  exists P : C j.+1, [/\ integral_polyhedral j.+1 P, IFlat j.+1 K (P - T),
    forall hPT : IFlat j.+1 K (P - T), Size j.+1 K (P - T) hPT <= rho,
    (N j.+1 P <= N j.+1 T + rho%:E)%E & (M j.+1 P <= M j.+1 T + rho%:E)%E].
Proof.
move=> hI hrho hInt.
have hTN := integral_current_is_normal hI.
have [hTF hTM] := normal_current_is_flat_finite_mass hTN.
have hBN := normal_current_boundary hTN.
have [hBTF hBTM] := normal_current_is_flat_finite_mass hBN.
have [a [ha eA]] := current_finite_mass_value hTM.
have [b [hb eB]] := current_finite_mass_value hBTM.
have hTC : compact [set x : XT | spt j.+1 T x].
  have [K0 hK0] := hTF.
  exact: current_support_compact_bound (flat_current_supported_support hK0).
have [dt [hdt hdtK]] := integral_approximation_interior_tube hTC hInt.
pose B : R := 2 ^+ j.+1.
have hB0 : 0 <= B by apply: exprn_ge0.
pose c := (1 + B) * (a + b) + 1.
have hc : 0 < c.
  have : 0 <= (1 + B) * (a + b) by apply: mulr_ge0; lra.
  by rewrite /c; lra.
pose eps := Num.min (Num.min dt 1) (rho / c).
have he0 : 0 < eps by rewrite !lt_min hdt ltr01 divr_gt0.
have hedt : eps <= dt by rewrite /eps !ge_min lexx.
have he1 : eps <= 1 by rewrite /eps !ge_min lexx orbT.
have herc : eps * c <= rho.
  have : eps <= rho / c by rewrite /eps ge_min lexx orbT.
  by rewrite ler_pdivlMr.
clearbody eps.
have [P [f [k hC]]] := @federer_4_2_20 R h2 n j.+1 hFull T eps hI he0.
have h1e : 0 < 1 + eps by lra.
have hfLip := integral_approximation_lipschitz hC.
have hdisp := integral_approximation_displacement hC.
have hfL : @is_locally_metric_lipschitz R XT XT Full f :=
  straightening_lipschitz_local h1e hfLip.
have hidLip : forall x y : X, NX (x - y) <= (1 + eps) * NX (x - y).
  by move=> x y; exact: polyhedral_straightening_identity_lipschitz (ltW he0).
have hidL : @is_locally_metric_lipschitz R XT XT Full (fun x : X => x).
  exact: (straightening_lipschitz_local h1e hidLip).
have hidD : is_norm_diffeomorphism hNX hNX Full Full (fun x : X => x)
    (fun x : X => x) 1.
  exact: polyhedral_straightening_identity_diffeomorphism.
have hfM := integral_approximation_majorant
  (norm_diffeomorphism_forward_class (integral_approximation_diffeomorphism hC))
  (ltW h1e) hfLip.
have hidM := integral_approximation_majorant
  (norm_diffeomorphism_forward_class hidD) (ltW h1e) hidLip.
pose F := Push j.+1 f hfL T hTF.
have hPF : (N j.+1 (P - F) <= eps%:E)%E :=
  integral_approximation_normal_mass hC hImage hfL hTF.
have hBand : forall t x, 0 <= t <= 1 -> spt j.+1 T x ->
    Full ((1 - t) *: x + t *: f x) := fun _ _ _ _ => Logic.I.
pose hBandB := fun t x ht (hx : spt j (bd j T) x) =>
  hBand t x ht (@current_boundary_support_subset R h2 n j Full hFull T x hx).
pose hBTF' := @flat_current_boundary R h2 n j Full hFull T hTF.
pose Q := Chain j.+1 (fun x : X => x) f hidL hfL T hTF hBand.
pose QB := Chain j (fun x : X => x) f hidL hfL (bd j T) hBTF' hBandB.
have hForm : F - T = bd j.+1 Q + QB.
  have e := @current_lipschitz_affine_homotopy_positive_formula R h2 n n Full
    Full hFull hFull (fun x : X => x) f hImage hImage hidL hfL j T hTF hBand.
  rewrite (@current_flat_lipschitz_identity_pushforward R h2 n j.+1 Full hFull
    hImage hidL T hTF) in e.
  exact: e.
have eD : P - T = (P - F + QB) + bd j.+1 Q.
  by rewrite -addrA [QB + _]addrC -hForm addrA subrK.
(* rectifiability *)
have hLaw := @current_time_product_rectifiable_law_holds R h2 n.
have hTR : rectifiable j.+1 T := integral_current_is_rectifiable hI.
have hBI : integral j (bd j T).
  by have [K1 hK1] := hI; exists K1; exact: integral_current_boundary_supported.
have hBTR : rectifiable j (bd j T) := integral_current_is_rectifiable hBI.
have hQR : rectifiable j.+2 Q.
  exact: (@current_lipschitz_affine_chain_rectifiable R h2 n n Full Full hFull
    hFull (fun x : X => x) f hidL hfL j.+1 T hTF hBand hLaw hTR).
have hQBR : rectifiable j.+1 QB.
  exact: (@current_lipschitz_affine_chain_rectifiable R h2 n n Full Full hFull
    hFull (fun x : X => x) f hidL hfL j (bd j T) hBTF' hBandB hLaw hBTR).
have hPI : integral j.+1 P := integral_polyhedral_current_is_integral
  (integral_approximation_polyhedral hC).
have hFI : integral j.+1 F :=
  @polyhedral_straightening_push_integral R h2 n j hFull f hImage hfL T hTF hI.
have hISub := @integral_current_union_subgroup R h2 n j.+1 Full hFull.
have hPFI : integral j.+1 (P - F).
  apply: (subgroup_mul hISub) hPI _.
  exact: (subgroup_inv hISub) hFI.
have hRSub := @rectifiable_current_union_subgroup R h2 n j.+1 Full hFull.
have hAR : rectifiable j.+1 (P - F + QB).
  exact: (subgroup_mul hRSub) (integral_current_is_rectifiable hPFI) hQBR.
(* supports *)
have hTubeK : forall y, tube (spt j.+1 T) eps y -> IntK K y.
  move=> y hy; apply: hdtK.
  exact: (euclidean_closed_support_tube_mono
    (fun z (hz : spt j.+1 T z) => hz) hedt hy).
have hPspt : spt j.+1 P `<=` tube (spt j.+1 T) eps :=
  integral_approximation_support hC.
have hFspt : spt j.+1 F `<=` tube (spt j.+1 T) eps.
  move=> x hx.
  apply: (integral_approximation_image_tube hdisp).
  exact: (@current_flat_lipschitz_pushforward_support R h2 n n j.+1 Full Full
    hFull hFull f hImage hfL T hTF x hx).
have hQspt : spt j.+2 Q `<=` tube (spt j.+1 T) eps :=
  @integral_approximation_chain_tube j.+1 f hidL hfL T hTF hBand eps hdisp.
have hQBspt : spt j.+1 QB `<=` tube (spt j.+1 T) eps.
  apply: subset_trans (@integral_approximation_chain_tube j f hidL hfL
    (bd j T) hBTF' hBandB eps hdisp) _.
  exact: euclidean_closed_support_tube_mono
    (@current_boundary_support_subset R h2 n j Full hFull T) (lexx eps).
have hAspt : spt j.+1 (P - F + QB) `<=` tube (spt j.+1 T) eps.
  apply: integral_approximation_support_add hQBspt.
  exact: integral_approximation_support_sub hPspt hFspt.
have hAK : Rect j.+1 K (P - F + QB).
  apply: (rectifiable_current_interior_index hAR)=> x hx.
  exact: hTubeK x (hAspt x hx).
have hQK : Rect j.+2 K Q.
  apply: (rectifiable_current_interior_index hQR)=> x hx.
  exact: hTubeK x (hQspt x hx).
have hIF : IFlat j.+1 K (P - T).
  exists (P - F + QB), Q; split; first exact: hAK.
  by split; [exact: hQK | exact: eD].
(* masses *)
have eN : forall W : C j.+1, N j.+1 W = (M j.+1 W + M j (bd j W))%E :=
  fun W => erefl.
have hPFN := integral_current_is_normal hPFI.
have [_ hPFM] := normal_current_is_flat_finite_mass hPFN.
have [_ hBPFM] :=
  normal_current_is_flat_finite_mass (normal_current_boundary hPFN).
have [d1 [hd1 eD1]] := current_finite_mass_value hPFM.
have [d2 [hd2 eD2]] := current_finite_mass_value hBPFM.
have hd12 : d1 + d2 <= eps by move: hPF; rewrite eN eD1 eD2 -EFinD lee_fin.
have hFM : (M j.+1 F <= ((1 + eps) ^+ j.+1 * a)%:E)%E.
  have := integral_approximation_push_mass hfL hTF (ltW h1e) hfLip hTM.
  by rewrite eA -EFinM.
have hBFM : (M j (bd j F) <= ((1 + eps) ^+ j * b)%:E)%E.
  rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n j Full Full
    hFull hFull f hImage hfL T hTF hBTF).
  have := integral_approximation_push_mass hfL hBTF (ltW h1e) hfLip hBTM.
  by rewrite eB -EFinM.
have hQM : (M j.+2 Q <= (eps * (1 + eps) ^+ j.+1 * a)%:E)%E.
  exact: (@integral_approximation_chain_mass j.+1 (fun x : X => x) f hidL
    hfL T hTF hBand (1 + eps) eps a hidM hfM (ltW h1e) hdisp eA).
have hQBM : (M j.+1 QB <= (eps * (1 + eps) ^+ j * b)%:E)%E.
  exact: (@integral_approximation_chain_mass j (fun x : X => x) f hidL hfL
    (bd j T) hBTF' hBandB (1 + eps) eps b hidM hfM (ltW h1e) hdisp eB).
have hd1' : (M j.+1 (P - F) <= d1%:E)%E by rewrite eD1.
have hd2' : (M j (bd j (P - F)%R) <= d2%:E)%E by rewrite eD2.
have hAM : (M j.+1 (P - F + QB) <= (d1 + eps * (1 + eps) ^+ j * b)%:E)%E.
  have := current_finite_mass_linear_bound 1 hd1' hQBM.
  by rewrite scale1r normr1 mul1r.
have hPM : (M j.+1 P <= (d1 + (1 + eps) ^+ j.+1 * a)%:E)%E.
  have := current_finite_mass_linear_bound 1 hd1' hFM.
  by rewrite scale1r normr1 mul1r subrK.
have hBPM : (M j (bd j P) <= (d2 + (1 + eps) ^+ j * b)%:E)%E.
  have := current_finite_mass_linear_bound 1 hd2' hBFM.
  by rewrite scale1r normr1 mul1r linearB /= subrK.
have hL0 : 0 <= (1 + eps) ^+ j by apply: exprn_ge0; exact: ltW.
have hL01 : (1 + eps) ^+ j <= (1 + eps) ^+ j.+1.
  by rewrite exprS; clear -he0 hL0; nra.
have hL1 : (1 + eps) ^+ j.+1 <= 1 + eps * B :=
  straightening_power_bound j.+1 (ltW he0) he1.
have [hE1 hE2 hE3] := integral_approximation_corollary_estimate ha hb hB0
  he0 he1 herc hd1 hd2 hd12 hL0 hL01 hL1.
exists P; split.
- exact: integral_approximation_polyhedral hC.
- exact: hIF.
- move=> hPT.
  have hLow := @integral_flat_size_lower R h2 n j.+1 Full hFull K (P - T)
    (Size j.+1 K (P - T) hPT)
    (@IntegralFlatSize.laws R h2 n j.+1 Full hFull K (P - T) hPT)
    (P - F + QB) Q hAK hQK eD.
  have := le_trans hLow (leeD hAM hQM).
  rewrite -EFinD lee_fin=> hSz.
  exact: le_trans hSz hE1.
- rewrite !eN eA eB.
  apply: le_trans (leeD hPM hBPM) _.
  by rewrite -!EFinD lee_fin.
- rewrite eA.
  apply: le_trans hPM _.
  by rewrite -EFinD lee_fin.
Qed.

(** Source for [integral_approximation_mass_corollary]: Federer 4.2.21,
    p. 418, in every degree m, together with M(P) <= M(T) + rho, which
    its proof gives in the form M(P) <= M(f# T) + eps <= (1 + eps)^m M(T)
    + eps and which 4.2.22, p. 418, uses ("the second conclusion follows
    from 4.2.21"). *)
Theorem integral_approximation_mass_corollary (m : nat) (K : Index)
    (T : C m) (rho : R) :
  integral m T -> 0 < rho -> (forall x, spt m T x -> IntK K x) ->
  exists P : C m, [/\ integral_polyhedral m P, IFlat m K (P - T),
    forall hPT : IFlat m K (P - T), Size m K (P - T) hPT <= rho,
    (N m P <= N m T + rho%:E)%E & (M m P <= M m T + rho%:E)%E].
Proof.
move=> hI hrho hInt.
case: m T hI hInt=> [|j] T hI hInt.
  exact: (integral_approximation_corollary_zero K hI hrho).
exact: (integral_approximation_corollary_positive hI hrho hInt).
Qed.

(** Source for [federer_4_2_21]: Federer 4.2.21, p. 418 (Corollary), in
    every degree m, with 4.2.20 given by [federer_4_2_20]. *)
Theorem federer_4_2_21 (m : nat) :
  integral_approximation_4_2_21_statement h2 n m.
Proof.
move=> K T rho hI hrho hInt.
have [P [hP1 hP2 hP3 hP4 _]] :=
  integral_approximation_mass_corollary hI hrho hInt.
by exists P.
Qed.
End IntegralApproximationCorollary.
