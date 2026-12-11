(** Giusti (2003), section 10.4, equations (10.60)–(10.63).
    The volume Dirichlet solution of the Laplace system on a ball
    has the actual weak Hessian with the quadratic estimate preceding
    Stampacchia interpolation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerProductUP InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  Hom CurrentMapDifferential BilinearNegation EllipticSystemForms EllipticInnerTwoForm
  SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner EuclideanLebesgueDimensions
  EuclideanBallVolume MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit TopologicalBorel
  TotalScalarLpUP TotalScalarLpClosure RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryBallVolumeHessian BoundaryRoundPatchMeasure
  DirichletEuclideanMeasurability.
From Giusti2003 Require Import DirichletPhysicalVolumeSolution DirichletRestrictedApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletBallQuadraticHessian.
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
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation ball := [set x : E | `|x| < r].
Local Notation nu := (measure_restrict Leb ball).
Local Notation hn := (measure_restrict_is_measure hLeb ball).
Local Notation I f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation M V f := (is_measure_measurable_function nu (partial_function_total (f : E -> V))).
Local Notation L := (total_scalar_lp nu (2:R)%:E).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation total W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).

Theorem giusti_10_63_ball_laplace_quadratic_estimate_with_energy :
  exists K H0 (hB : forall x, ball x -> norm_domain_interior NX ball x), 0 <= K /\ 0 <= H0 /\
    forall g : X -> Y, (forall j : 'I_k, L (fun x => g x j)) ->
    exists (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) (W : 'I_m -> 'I_m -> 'I_k -> X -> R),
      M YT u /\ M HT F /\
      (forall i j, @has_weak_derivative R m ball hB 1%N (gt_one_coordinate_multiindex i)
        (fun x => u x j) (fun x => F x (e i) j)) /\
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I (fun x => dotH (F x) (d ball phi x)) s /\ I (fun x => -dotY (g x) (phi x)) s) /\
      (forall j, is_elliptic_system_test ball (theta j)) /\
      (exists a_j b_j : nat -> R,
        (forall j, M YT (fun x => theta j x-u x) /\ I (fun x => (NY (theta j x-u x))^+2) (a_j j)) /\
        (forall j, M HT (fun x => d ball (theta j) x-F x) /\ I (fun x => (NH (d ball (theta j) x-F x))^+2) (b_j j)) /\
        Lim a_j /\ Lim b_j) /\
      (forall i l j, L (W i l j) /\ @has_weak_derivative R m ball hB 1%N (gt_one_coordinate_multiindex i)
        (fun x => F x (e l) j) (W i l j)) /\
      exists a b c B, I (fun x => (NY (u x))^+2) a /\ I (fun x => (NH (F x))^+2) b /\
        I (fun x => (NY (g x))^+2) c /\ I (fun x => total W x) B /\ 0 <= B <= K*c /\ a+b+c <= H0*c.
Proof.
have [A [hA hOp]] := @elliptic_inner_two_form_exists R H dotH hH.
have hRank v w : 1*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w).
  rewrite mul1r hA (@euclidean_rank_one_inner_pairing R m k v w w).
  by rewrite (inner_norm_sqr hX v) (inner_norm_sqr hY w).
have [C [hB [hC hHessian]]] := @giusti_10_3_ball_volume_hessian R n k r hr A 1 1 ler01 hOp ltr01 hRank.
pose mass := euclidean_unit_ball_volume R m*r^+m.
have hMass : 0 < mass := mulr_gt0 (@euclidean_unit_ball_volumeE R m).2 (exprn_gt0 _ hr).
have hVol : Leb ball=mass%:E.
  have eB : (ball : set E) = [set x : E | `|x-0| < r].
    by apply/seteqP; split=> x; rewrite /= subr0.
  by rewrite eB; exact: (@euclidean_ball_measure R m 0 r hr).
have hBorel : borel_set (ball : set E).
  apply: open_borel_set.
  apply: (@inner_norm_openP R X _ hX ball).2.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX GX ball x).1 (@hB x hx).
pose rho := real_power (mass/(euclidean_unit_ball_volume R m)) (m%:R)^-1.
pose H0 := rho^+2*rho^+2+rho^+2+1.
pose K := C*H0.
have hH0 : 0 <= H0 := addr_ge0 (addr_ge0 (mulr_ge0 (sqr_ge0 rho) (sqr_ge0 rho))
  (sqr_ge0 rho)) ler01.
have hK : 0 <= K := mulr_ge0 hC hH0.
exists K,H0,hB; split=> //; split=> //.
move=> g hG.
pose load x := -g x.
have hLoad j : L (fun x => load x j).
  have h := @total_scalar_lp_scale R E nu hn (2:R)%:E (-1)%R (fun x => g x j) (hG j).
  have eL : (fun x => -1*g x j) = fun x => load x j.
    by apply: funext=> x; rewrite /load ffunE mulN1r.
  by rewrite eL in h.
destruct (@giusti_10_61_physical_dirichlet_solution_with_poincare R m k ball hB load hLoad mass
  (ltn0Sn n) hMass hVol hBorel) as (u & F & theta & hu & hF & _ & hFirst & hWeak & hEnergy & hTh & hApprox).
have hEq phi (hPhi : is_elliptic_system_test ball phi) : exists s,
    I (fun x => elliptic_form_value A (F x) (d ball phi x)) s /\ I (fun x => dotY (load x) (phi x)) s.
  have [s [hE hL]] := hWeak phi hPhi.
  exists s; split=> //.
  have eA : (fun x => elliptic_form_value A (F x) (d ball phi x)) = fun x => dotH (F x) (d ball phi x).
    by apply: funext=> x; rewrite hA.
  by rewrite eA.
have [b [c [hb [hc [hbc [a [ha hab]]]]]]] := hEnergy.
have [a_j [b_j [hAE [hDE [hLA hLB]]]]] := hApprox.
have hD p := @giusti_10_61_restricted_gradient_approximation R m k ball (theta p) F (b_j p)
  (hTh p) (hDE p).1 (hDE p).2.
have hM : M YT load.
  exact: (@giusti_10_61_euclidean_value_measurable R E k nu hn load (fun j => (hLoad j).2.1)).
have [W [hW [B [hBI /andP[hB0 hBC]]]]] :=
  @hHessian u load F theta a b c a_j b_j hu ha hF hb hM hc hEq hTh hAE hD hLA hLB.
have hAB : a <= rho^+2*(rho^+2*c) := le_trans hab (@ler_wpM2l R (rho^+2) (sqr_ge0 _) _ _ hbc).
have hAll : a+b+c <= H0*c.
  have eK : (rho^+2*rho^+2+rho^+2+1)*c = rho^+2*(rho^+2*c)+rho^+2*c+c by ring.
  by rewrite /H0 eK; exact: lerD (lerD hAB hbc) (lexx _).
have hFinal : B <= K*c.
  have h := @ler_wpM2l R C hC _ _ hAll.
  rewrite mulrA in h; exact: le_trans hBC h.
exists u,F,theta,W; split=> //; split=> //; split; first by move=> i j; exact: (hFirst (i,j)).
split.
- move=> phi hPhi; have [s [hEs hGs]] := hWeak phi hPhi.
  exists s; split=> //.
  have eG : (fun x => -dotY (g x) (phi x)) = fun x => dotY (load x) (phi x).
    by apply: funext=> x; rewrite /load (bilNl (inner_bilinear hY)).
  by rewrite eG.
split=> //; split; first by exists a_j,b_j.
split=> //; exists a,b,c,B; split=> //; split=> //; split.
- have eG : (fun x => (NY (g x))^+2) = fun x => (NY (load x))^+2.
    by apply: funext=> x; rewrite /load inner_normN.
  by rewrite eG.
by split=> //; split=> //; rewrite hB0.
Qed.

Theorem giusti_10_63_ball_laplace_quadratic_estimate :
  exists K (hB : forall x, ball x -> norm_domain_interior NX ball x), 0 <= K /\
    forall g : X -> Y, (forall j : 'I_k, L (fun x => g x j)) ->
    exists (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) (W : 'I_m -> 'I_m -> 'I_k -> X -> R),
      M YT u /\ M HT F /\
      (forall i j, @has_weak_derivative R m ball hB 1%N (gt_one_coordinate_multiindex i)
        (fun x => u x j) (fun x => F x (e i) j)) /\
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I (fun x => dotH (F x) (d ball phi x)) s /\ I (fun x => -dotY (g x) (phi x)) s) /\
      (forall j, is_elliptic_system_test ball (theta j)) /\
      (exists a_j b_j : nat -> R,
        (forall j, M YT (fun x => theta j x-u x) /\ I (fun x => (NY (theta j x-u x))^+2) (a_j j)) /\
        (forall j, M HT (fun x => d ball (theta j) x-F x) /\ I (fun x => (NH (d ball (theta j) x-F x))^+2) (b_j j)) /\
        Lim a_j /\ Lim b_j) /\
      (forall i l j, L (W i l j) /\ @has_weak_derivative R m ball hB 1%N (gt_one_coordinate_multiindex i)
        (fun x => F x (e l) j) (W i l j)) /\
      exists a b c B, I (fun x => (NY (u x))^+2) a /\ I (fun x => (NH (F x))^+2) b /\
        I (fun x => (NY (g x))^+2) c /\ I (fun x => total W x) B /\ 0 <= B <= K*c.
Proof.
have [K [H0 [hB [hK [_ h]]]]] := giusti_10_63_ball_laplace_quadratic_estimate_with_energy.
exists K,hB; split=> // g hG.
have [u [F [theta [W [hu [hF [hFirst [hEq [hTest [hApprox [hSecond hEnergy]]]]]]]]]]] := h g hG.
exists u,F,theta,W; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
have [a [b [c [B [ha [hb [hc [hB' [hB0 _]]]]]]]]] := hEnergy.
by exists a,b,c,B.
Qed.
End DirichletBallQuadraticHessian.
