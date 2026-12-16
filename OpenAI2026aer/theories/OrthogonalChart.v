(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Orthogonal coordinates in which the graph has horizontal
    tangent at the point under consideration. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.

From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrthogonalChart.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation RN d := (real_norm_metric_space (GN d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation hH := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm hH).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m l).
Local Notation GA := (projection_grassmann R n m).
Local Notation adj := euclidean_rectangular_adjoint.
(** Source for [aer_orthogonal_chart]: blueprint ce:constancy,
    first and last paragraphs. The orthogonal chart of Federer
    (1969), 3.1.19(5), p. 231, gives the differential at the centre.
    Use the normal coordinates of Kolasiński, Lemma 10.13(2). *)
Theorem aer_orthogonal_chart (S O : set (X n)) (b : X n) :
  (0 < m)%N -> @is_euclidean_submanifold R n m 2 S -> S b -> open O -> O b ->
  exists (W : set (X n)) (A : set (X m)) (T : GA)
      (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (psi : E m -> E n),
    [ /\ open W /\ W b /\ W `<=` O, mk2_8_2_projections T p q,
      is_norm_coordinate_system (GN n) (GN m) S W A p psi 2%N,
      norm_class (GN m) (GN l) A (fun x => q (psi x)) 2%N &
      D A (fun x => q (psi x)) (p b) = 0 ].
Proof.
move=> m0 surface sb oo ob.
have charts := (@federer_3_1_19 R n m 2 S m0 (leqW (ltnSn 1))).2.2.2.1 surface.
have [V [p0 [j0 [psi [nb [ortho [adjoint [_ [_ [_ [cp [into [section [inv diff]]]]]]]]]]]]]] :=
  charts b sb.
have [T [q frame]] := @mk2_10_13_chart_adjoint_projection_pair R m l p0 j0 ortho adjoint.
pose p := hom_of_linear p0.
have j_eq : hom_of_linear j0 = adj p.
  apply: hom_ext=> x; apply: (@inner_vectors_ext R (E n) _ (IP n))=> z.
  by rewrite euclidean_rectangular_adjoint_pairing hom_of_linearE
    (inner_symmetric (IP n)) -adjoint (inner_symmetric (IP m)).
have qj := (mk2_9_2_comparison_frame frame).2.2.2.2.2.2.2.1.
have bp := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
  n _ (@coordinate_basisP R n) p.
have bq := @norm_finite_linear_bounded R (E n) (E l) (N n) (N l) (GN n) (GN l)
  n _ (@coordinate_basisP R n) q.
pose Z := interior (V : set (RN n)) `&` O.
have oz : @open [the topologicalType of RN n] Z.
  exact: (openI (open_interior _) ((inner_norm_openP (IP n) O).1 oo)).
have zb : Z b := conj ((norm_domain_interior_neighbourhood (GN n) V b).1 nb) ob.
have zv : Z `<=` V by move=> y [iy _]; exact: interior_subset iy.
pose A := (p0 @` V) `&` (psi @^-1` Z).
pose W := Z `&` (p @^-1` A).
have oa := @norm_class_zero_open_preimage R (E m) (E n) (N m) (N n) (GN m) (GN n)
  (p0 @` V) Z psi (norm_class_continuous cp) oz.
have lin := @norm_class_linear R (E n) (E m) (N n) (N m) (GN n) (GN m) Z p 2
  (fun y zy => (norm_domain_interior_neighbourhood (GN n) Z y).2 (oz y zy)) bp.
have ow := @norm_class_zero_open_preimage R (E n) (E m) (N n) (N m) (GN n) (GN m)
  Z A p (norm_class_continuous lin) oa.
have ab : A (p b).
  split; first by exists b; first exact: zv zb.
  by rewrite /preimage /= /p (inv b (conj sb (zv _ zb))).
have ai x (ax : A x) := (norm_domain_interior_neighbourhood (GN m) A x).2 (oa x ax).
have local_cp := norm_class_open_restriction (@subIsetl _ _ _) ai cp.
exists W,A,T,p,q,psi; split=> //.
- split; first exact: (inner_norm_openP (IP n) W).2 ow.
  split; first exact: conj zb ab.
  by move=> y [[_ oy] _].
- constructor.
  + apply: (norm_class_open_restriction (@subIsetl _ _ _) _ lin).
    move=> y wy; exact: (norm_domain_interior_neighbourhood (GN n) W y).2 (ow y wy).
  + exact: local_cp.
  + by move=> y [_ ay].
  + apply/seteqP; split.
    * move=> _ [x [vx zx] <-]; split; first exact: (into x vx).1.
      by split=> //; rewrite /preimage /= /p (section x vx).
    move=> y [sy [zy ay]]; exists (p y)=> //; exact: inv (conj sy (zv _ zy)).
  by move=> x [vx _]; exact: section vx.
- exact: (@norm_class_postcompose_linear R (E m) (E n) (E l) (N m) (N n) (N l)
    (GN m) (GN n) (GN l) A psi q 2 bq local_cp).
have dpsi := norm_differential_restrict (@subIsetl _ _ _) (ai _ ab) diff.
rewrite (current_map_differential_unique (@norm_differential_postcompose R (E m) (E n) (E l) (N m) (N n) (N l) (GN m) A psi (p b) _ q dpsi bq)).
by apply: hom_ext=> x; rewrite hom_compE j_eq qj.
Qed.
End OrthogonalChart.
