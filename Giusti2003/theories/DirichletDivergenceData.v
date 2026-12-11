(** Giusti (2003), section 10.3, Theorem 10.15.
    Retain the actual weak Dirichlet solution and its smooth
    approximants for a pure divergence load on a ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates NormDifferentialUP NormOpenDomainLaws
  EuclideanRankOneInner Bilinear EllipticSystemForms EllipticInnerTwoForm CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionBasic MeasurableTotalBasic LatticeL1ApproximationLaws RealTotalCharacteristicBounds ExtendedRealOrderLimit.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import InteriorDirichletVolumeSolution.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletDivergenceData.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variables (z : E) (r : R).
Local Notation U := [set x : E | NX (x-z)<r].
Local Notation hU := (@norm_open_ball_domain_interior R X NX (inner_norm_real_norm hX) z r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ I (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ I (fun x => (NH (f x))^+2) a).
Local Notation D phi := (@current_map_differential R m k U phi).
Local Notation Lim z0 := (extended_order_limit (fun j => (z0 j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).

Record giusti_10_57_divergence_data (f : X -> H) := GiustiDivergenceData {
  divergence_value : X -> Y;
  divergence_gradient : X -> H;
  divergence_test : nat -> X -> Y;
  divergence_value_moment : R;
  divergence_gradient_moment : R;
  divergence_load_moment : R;
  divergence_value_error : nat -> R;
  divergence_gradient_error : nat -> R;
  divergence_value_quadratic : MY divergence_value divergence_value_moment;
  divergence_gradient_quadratic : MH divergence_gradient divergence_gradient_moment;
  divergence_load_quadratic : MH f divergence_load_moment;
  divergence_weak_gradient : forall i j, @has_weak_derivative R m U hU 1%N
    (gt_one_coordinate_multiindex i) (fun x => divergence_value x j) (fun x => divergence_gradient x (e i) j);
  divergence_equation : forall phi, is_elliptic_system_test U phi -> exists s : R,
    I (fun x => dotH (divergence_gradient x) (D phi x)) s /\ I (fun x => dotH (f x) (D phi x)) s;
  divergence_smooth_test : forall j, is_elliptic_system_test U (divergence_test j);
  divergence_value_convergence : forall j, MY (fun x => divergence_test j x-divergence_value x) (divergence_value_error j);
  divergence_gradient_convergence : forall j, MH (fun x => D (divergence_test j) x-divergence_gradient x) (divergence_gradient_error j);
  divergence_convergence : Lim divergence_value_error /\ Lim divergence_gradient_error;
  divergence_poincare : divergence_value_moment <= r^+2*divergence_gradient_moment;
  divergence_energy_bound : divergence_gradient_moment <= 2*divergence_load_moment
}.

Theorem giusti_10_57_ball_laplace_divergence_data (f : X -> H) a :
  0 < r -> MH f a -> inhabited (giusti_10_57_divergence_data f).
Proof.
move=> hr hf.
have [A [hA _]] := @elliptic_inner_two_form_exists R H dotH hH.
have hRank v w : 1*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w).
  rewrite mul1r hA (@euclidean_rank_one_inner_pairing R m k v w w).
  by rewrite (inner_norm_sqr hX v) (inner_norm_sqr hY w).
have hZero : MY (fun _ => 0) 0.
  split; first exact: (@measurable_total_constant R E YT mu hm 0).
  have e0 : (fun _ : E => (NY (0:Y))^+2) = fun _ : E => (0:R).
    by apply: funext=> x; rewrite inner_norm0 expr0n.
  by rewrite e0; exact: real_total_zero_integral hm.
have [u [F [theta [p [b [a_j [b_j [hu [hF [hWd [hEq [hP [hB [hT [ha [hb [hLa hLb]]]]]]]]]]]]]]]]] :=
  @giusti_10_33_ball_dirichlet_solution R n k A 1 ltr01 hRank z r hr f (fun _ => 0) a 0 hf hZero.
have hEq0 phi : is_elliptic_system_test U phi -> exists s : R,
    I (fun x => dotH (F x) (D phi x)) s /\ I (fun x => dotH (f x) (D phi x)) s.
  move=> ht; have [s [hs hs0]] := hEq phi ht.
  have eA : (fun x => elliptic_form_value A (F x) (D phi x)) = fun x => dotH (F x) (D phi x).
    by apply: funext=> x; rewrite hA.
  have ez : (fun x => dotH (f x) (D phi x)+dotY 0 (phi x)) = fun x => dotH (f x) (D phi x).
    by apply: funext=> x; rewrite (bil0l (inner_bilinear hY)) addr0.
  rewrite eA in hs; rewrite ez in hs0.
  by exists s.
have hB0 : b <= 2*a by move: hB; rewrite invr1 expr1n mulr1 mulr0 addr0.
constructor.
exact: (@GiustiDivergenceData f u F theta p b a a_j b_j hu hF hf hWd hEq0 hT ha hb
  (conj hLa hLb) hP hB0).
Qed.
End DirichletDivergenceData.
