(** Federer (1969), 4.2.12, printed p. 409: if E is a subset of R^n,
    0 < m < n and I^m_1(E) = 0, then
    H^m(sigma_m[g(E) /\ dmn sigma_m]) = 0 for almost all isometries g
    of R^n. The isometries are written g = tau_a o t with t in O(n)
    and a in R^n, and "almost all" refers to theta_n x L^n (2.7.16,
    p. 140). Proof as printed: sigma_m | xi(B) = xi o rho o xi^{-1} for
    xi in Xi, where rho is the projection of 4.2.4 with centre U
    (4.2.6, p. 404); xi^{-1} o g is an isometry h, and rho o h is h
    followed by a projection with centre h^{-1}(U)
    (CubicalProjectionNullChamber.v). By 4.2.11 (in the parameter form
    of ProjectionNullImageCore.v) the set of planes h^{-1}(U) for which
    the image of E is H^m null is conull; its inverse image under
    (t,a) |-> (h^{-1} as parameter of 2.7.16(7)) is theta_n x L^n
    conull (CubicalProjectionNullHaar.v, CubicalProjectionNullPullback.v).
    Since Xi is countable and R^n = U{xi(B) : xi in Xi}, the
    conclusion holds for almost all (t,a). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm FiniteCoordinates Hom TensorUP RealMetricBackground
  TopologicalGroupUP TopologicalGroupLaws TopologicalProductMaps
  EuclideanProjectionSpace EuclideanOrthogonalInvariantMeasures
  OrthogonalInjectionSpaces OrthogonalGroupTopology IsotropyGroupTopology
  LinearGroupTopology LinearGroupSealed HomogeneousSpaceUP
  OrthogonalMaps OrthogonalGroupHaarMeasure CoordinateProjection
  InitialIndices CompactGroupHaarNormalisation AffineSubspaceInvariantMeasure
  IntegralGeometricMeasure EuclideanLebesgueDimensions EuclideanLebesgueHaar
  EuclideanLebesgueTranslation EuclideanEpimorphismNull MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSplit ProductMeasure
  CountablyMeasurableUP CountablyMeasurableBasic CountableBorelProduct
  CountableOpenBaseUP BorelRegularMeasureUP OrthogonalHaarRegularity
  LipschitzUP HausdorffMeasure NullLipschitzArea NormMetricScaleContinuity
  MetricIsometricInjectionAffine
  CentralProjectionDifferential CentralProjectionCoordinate
  ProjectionNullImageCore CubicalRetraction CubicalRetractionSymmetry
  CubicalRetractionCentral CubicalRetractionChambers
  CubicalProjectionNullHaar CubicalProjectionNullPullback
  CubicalProjectionNullChamber.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalProjectionNull.
Variable R : realType.
Variables n m : nat.
Hypothesis hmn : (m < n)%N.
Local Notation X := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation O := (euclidean_orthogonal_group R n).
Local Notation En := (inner_metric_space hBn).
Local Notation E1 := (inner_metric_space (@euclidean_inner_productP R m.+1)).
Local Notation NX := (inner_norm hBn).
Local Notation om := (@orthogonal_element_map R X _ hBn n _ hbn).
Variables (mulO : O -> O -> O) (invO : O -> O) (eO : O).
Hypothesis hO : is_subgroup_restriction (linear_group_mul hBn hbn)
  (linear_group_inv hBn hbn) (linear_group_unit hBn hbn) O mulO invO eO.
Variable theta : set O -> \bar R.
Hypothesis htheta : is_normalised_haar_measure mulO theta.
Local Notation hth := (orthogonal_haar_is_measure htheta).
Local Notation hLn := (@euclidean_lebesgue_is_measure R n).
Local Notation hL1 := (@euclidean_lebesgue_is_measure R m.+1).
Local Notation P1 := (product_measure hth hLn).
Local Notation P2 := (product_measure hth hL1).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n m).
Local Notation B := (@cubical_chamber R n).
Local Notation Xi := (@cubical_symmetry_group R n).
Local Notation c0 := (@central_coordinate_centre R n m).
Local Notation alpha0 := (@central_coordinate_alpha R n m hmn).
Local Notation beta0 := (@central_coordinate_beta R n m).
Local Notation lam := (Lambda_initial hmn).
Local Notation pi := (@coordinate_projection R n m.+1 lam).
Local Notation Hm := (@hausdorff_measure R En m).
Variable E : set En.

(** Source for [cubical_initial_projection]: the projection
    x |-> (x_1, ..., x_(m+1)) in O*(n,m+1), Federer 1.7.4, p. 31, whose
    kernel is the direction of the centre U of 4.2.6, p. 404;
    supporting 4.2.12, p. 409. *)
Definition cubical_initial_projection : {linear R_n R n -> R_n R m.+1} :=
  GRing.Linear.clone _ _ _ _ pi _.

(** Source for [cubical_isometry_part]: the set
    sigma_m[g(E) /\ xi(B) /\ dmn sigma_m] for g = tau_a o t, Federer
    4.2.12, p. 409. *)
Definition cubical_isometry_part (z : O * X) (xi : X -> X) : set X :=
  sigma @` [set x | ((fun e => om z.1 e + z.2) @` E) x /\ (xi @` B) x /\
    0 < u m x].

(** Source for [cubical_initial_projection_kernel]: the kernel of the
    projection consists of the vectors whose first m+1 coordinates
    vanish; supporting Federer 4.2.12, p. 409. *)
Lemma cubical_initial_projection_kernel (v : X) :
  pi v = 0 -> forall i : 'I_n, (i <= m)%N -> v i = 0.
Proof.
move=> hv i hi.
have := congr1 (fun w : R_n R m.+1 => w (Ordinal (hi : (i < m.+1)%N))) hv.
rewrite coordinate_projectionE /Lambda_initial /initial_tuple tnth_mktuple.
rewrite [(0 : R_n R m.+1) _]ffunE=> <-; congr (v _); exact: val_inj.
Qed.

Section FixedProjection.
Variable pp : euclidean_projection_space R n m.+1.
Hypothesis hpp : forall x, euclidean_projection_linear pp x = pi x.
Local Notation Ap := (orthogonal_projection_action
  (@euclidean_inner_productP R m.+1) hBn hbn hO).

(** Source for [cubical_orbit_eval]: the member of the orbit of p
    under the orthogonal group indexed by s is p o s^{-1}; supporting
    Federer 4.2.12, p. 409. *)
Lemma cubical_orbit_eval s w :
  euclidean_projection_linear (orbit_map Ap pp s) w = pi (om (invO s) w).
Proof.
rewrite -hpp /orbit_map /euclidean_projection_linear !hom_as_linearE.
exact: orthogonal_projection_actionE.
Qed.

Local Notation Good := [set z : O * E1 | forall (c : En)
  (alpha : {linear R_n R n -> R^o}) (beta : {linear R_n R n -> R_n R n}),
  euclidean_projection_linear (orbit_map Ap pp z.1) c = z.2 ->
  (forall w, euclidean_projection_linear (orbit_map Ap pp z.1) w = 0 ->
    alpha w = 0 /\ beta w = 0) ->
  Hm (central_image c alpha beta E) = 0%E].

(** Source for [cubical_symmetry_null]: for xi in Xi and
    (theta_n x L^n) almost all (t,a),
    H^m(sigma_m[g(E) /\ xi(B) /\ dmn sigma_m]) = 0 with g = tau_a o t,
    Federer 4.2.12, p. 409. *)
Lemma cubical_symmetry_null xi : Xi xi ->
  measure_almost_everywhere P2 Good ->
  measure_almost_everywhere P1
    [set z | Hm (cubical_isometry_part z xi) = 0%E].
Proof.
move=> hxi hgood.
have [bx hdx _ _] := hxi.
have [eta hxe hex] := bx.
have hd : forall x y : X, @mdist R En (eta x) (eta y) = @mdist R En x y.
  by move=> x y; rewrite !inner_metric_distanceE -hdx !hex.
have [hlin horth] := metric_isometric_injection_linear_part hd.
pose Leta : {linear X -> X} := HB.pack (fun x => eta x - eta 0)
  (GRing.isLinear.Build R X X *:%R _ hlin).
have horth' : is_orthogonal_map (@euclidean_inner_product R n)
  (@euclidean_inner_product R n) Leta := horth.
pose LO : O := orthogonal_element_of hBn hbn horth'.
have hT := lch_group_topological (orthogonal_group_lch hO).
have hG := topological_group_laws hT.
pose F := fun t => invO (mulO LO t).
have hic : continuous invO := topological_group_inv_continuous hT.
have hmc : continuous (fun p : O * O => mulO p.1 p.2) :=
  topological_group_mul_continuous hT.
have hFc : continuous F.
  move=> t; apply: (@continuous_comp _ _ _ (mulO LO) invO t); last first.
    exact: hic.
  apply: (@continuous_comp _ _ _ (fun s : O => (LO, s))
    (fun p : O * O => mulO p.1 p.2) t); last first.
    exact: hmc.
  apply: topological_pair_continuous; first by move=> s; exact: cst_continuous.
  by move=> s; exact: cvg_id.
have hF S : theta S = 0%E -> theta (F @^-1` S) = 0%E.
  by rewrite /F (orthogonal_haar_reverse_preimage hO htheta).
have hlin' : linear (fun x => eta 0 - eta x).
  move=> r x y /=; have h := hlin r x y; rewrite /= in h.
  rewrite -[LHS]opprB h -[eta 0 - eta x]opprB -[eta 0 - eta y]opprB.
  by rewrite scalerN opprD.
pose Neta : {linear X -> X} := HB.pack (fun x => eta 0 - eta x)
  (GRing.isLinear.Build R X X *:%R _ hlin').
pose Q := fun a : X => pi (c0 - eta a).
pose d := pi (c0 - eta 0).
have hQE a : Q a = d + linear_comp cubical_initial_projection Neta a.
  rewrite /Q /d /linear_comp /= -linearD; congr pi.
  by rewrite addrA subrK.
have [Lq hLq] := core_affine_lipschitz d
  (linear_comp cubical_initial_projection Neta).
have hQc : continuous (Q : En -> E1).
  apply: (metric_fixed_lipschitz_continuous hLq.1)=> x y.
  by rewrite !hQE; exact: (hLq.2 x y I I).
have hQ T : euclidean_lebesgue_measure m.+1 T = 0%E ->
    euclidean_lebesgue_measure n (Q @^-1` T) = 0%E.
  move=> hT0.
  have hTe : [set y | T (d + y)] = [set - d + x | x in T].
    apply/seteqP; split=> y.
      by move=> hy; exists (d + y)=> //; rewrite addKr.
    by move=> [x hx <-]; rewrite /= addNKr.
  have hT1 : euclidean_lebesgue_measure m.+1 [set y | T (d + y)] = 0%E.
    by rewrite hTe euclidean_lebesgue_translation.
  have hsur : forall y, exists x,
      linear_comp cubical_initial_projection Neta x = y.
    move=> y.
    exists (xi (eta 0 - @coordinate_injection R n m.+1 lam y)).
    rewrite /linear_comp /= hxe opprB addrC subrK.
    exact: coordinate_projection_injectionK.
  have := euclidean_epimorphism_preimage_null hsur hT1.
  congr (_ = _); congr (euclidean_lebesgue_measure n _).
  by apply/seteqP; split=> x /=; rewrite hQE.
have hwt : measure_countably_measurable theta setT.
  apply: finite_measurable_set_countably_measurable.
    exact: (measure_measurable_whole hth).
  by rewrite htheta.2 ltry.
have [_ [hr1 hw1]] := countable_borel_product_background hth hLn
  (orthogonal_group_countable_base R n) (euclidean_countable_open_base R n)
  (orthogonal_normalised_haar_borel_regular hO htheta)
  (euclidean_lebesgue_borel_regular R n) hwt
  (euclidean_lebesgue_countably_measurable R n).
have [_ [hr2 _]] := countable_borel_product_background hth hL1
  (orthogonal_group_countable_base R n)
  (euclidean_countable_open_base R m.+1)
  (orthogonal_normalised_haar_borel_regular hO htheta)
  (euclidean_lebesgue_borel_regular R m.+1) hwt
  (euclidean_lebesgue_countably_measurable R m.+1).
have hP1 := product_measure_is_measure hth hLn.
have hpull := @product_null_pullback R O O En E1 theta theta _ _ hth hth
  hLn hL1 hP1 hr1 hw1 hr2 F Q hFc hQc hF hQ _ hgood.
apply: (measure_null_subset hP1 _ hpull)=> -[t a] hbad hgd; apply: hbad.
pose g := fun e => om t e + a.
have hom0 : om t 0 = 0.
  by have := linear0 (hom_as_linear (om t)); rewrite hom_as_linearE.
pose c' := om (invO t) (xi c0 - a).
pose Lam : {linear X -> X} := hom_as_linear (om (mulO LO t)).
have hLamE x : Lam x = eta (om t x) - eta 0.
  by rewrite /Lam hom_as_linearE (orthogonal_element_mulE hO).
have hLam x : eta (g x) = eta (g 0) + Lam x.
  have h := hlin 1 (om t x) a; rewrite /= !scale1r in h.
  rewrite hLamE /g hom0 add0r -[LHS](subrK (eta 0)) h.
  by rewrite -addrA subrK addrC.
have hc : eta (g c') = c0.
  by rewrite /g /c' (proj2 (orthogonal_element_inv hO t)) subrK hxe.
have hincl := @cubical_chamber_image R n m hmn xi eta g Lam c' E hxi hxe
  hLam hc.
have hLc : Lam c' = c0 - eta a.
  by rewrite -hc (hLam c') /g hom0 add0r [RHS]addrC addKr.
have hz : euclidean_projection_linear (orbit_map Ap pp (F t)) c' = Q a.
  by rewrite cubical_orbit_eval /F (group_invK hG) /Q -hLc.
have hker w : euclidean_projection_linear (orbit_map Ap pp (F t)) w = 0 ->
    linear_comp alpha0 Lam w = 0 /\ linear_comp beta0 Lam w = 0.
  rewrite cubical_orbit_eval /F (group_invK hG)=> hw.
  have hv := cubical_initial_projection_kernel hw.
  split.
    by rewrite /linear_comp /= central_coordinate_alphaE hv.
  apply/ffunP=> i; rewrite /linear_comp /=.
  by rewrite central_coordinate_betaE ffunE; case: ifP=> hi //; rewrite hv.
have hnull := hgd c' (linear_comp alpha0 Lam) (linear_comp beta0 Lam) hz
  hker.
have hlip : is_metric_lipschitz_bound setT
    (fun w : En => (xi (c0 - c' + w) : En)) 1.
  split; first exact: ler01.
  move=> x y _ _; rewrite mul1r !inner_metric_distanceE hdx.
  by rewrite opprD addrACA subrr add0r lexx.
apply: (measure_null_subset (@hausdorff_measure_is_measure R En m) hincl).
exact: (null_hausdorff_lipschitz_image hlip hnull).
Qed.

End FixedProjection.

(** Source for [federer_4_2_12]: "If E is a subset of R^n, 0 < m < n
    and I^m_1(E) = 0, then H^m(sigma_m[g(E) /\ dmn sigma_m]) = 0 for
    almost all isometries g of R^n", Federer 4.2.12, p. 409, with
    g = tau_a o t for (theta_n x L^n) almost all (t,a) in O(n) x R^n. *)
Theorem federer_4_2_12 :
  (0 < m)%N -> @integral_geometric_measure R n m (ltnW hmn) 1 E = 0%E ->
  measure_almost_everywhere P1
    [set z : O * X | Hm (sigma @` [set x |
      ((fun e => om z.1 e + z.2) @` E) x /\
      cubical_retraction_domain m x]) = 0%E].
Proof.
move=> hm0 hE.
have [pp hpp] := euclidean_projection_linear_complete
  (@coordinate_projection_orthogonal R n m.+1 lam).
have hgood := @projection_null_image_parameters R n mulO invO eO hO theta
  htheta hth m m.+1 erefl (ltnW hmn) pp E hm0 hE.
have hP1 := product_measure_is_measure hth hLn.
have hall := measure_almost_everywhere_countable hP1
  (@federer_4_2_6_symmetry_countable R n)
  (fun xi hxi => cubical_symmetry_null hpp hxi hgood).
apply: (measure_almost_everywhere_mono hP1 _ hall)=> z hz.
apply: (measure_null_subset (@hausdorff_measure_is_measure R En m) _
  (measure_null_countable_union (@hausdorff_measure_is_measure R En m)
    (@federer_4_2_6_symmetry_countable R n) hz)).
move=> _ [x [hgx hux] <-].
have [xi [hxi [y [hy _ hyx]]]] := cubical_domain_chamber hmn hux.
exists xi=> //; exists x=> //; split=> //; split=> //.
by exists y.
Qed.

End CubicalProjectionNull.
