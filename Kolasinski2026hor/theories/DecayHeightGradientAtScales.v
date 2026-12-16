(** Kolasiński, Lemma 9.24. The 9.22 gradient on 32 s is the
    restriction of the 9.23 gradient on 64 s. The energy and
    distribution used in 9.17 and 9.19 use the same barycentre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormDifferentialUP
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureBasic MeasureRestriction BorelRegularMeasureUP
  TotalScalarLpUP TotalScalarLpAlmostEquality TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP EllipticSystemForms Distributions LipschitzUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators NegativeNorms EnergyTestGradient AreaDirichletAlmostAgreement
  DecayCommonComparisonFamily DecayActualLipschitzGradient DecayComparisonSobolevRestriction
  DecayComparisonBoundaryData DecayHeightNormalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightGradientAtScales.
Variables (R : realType) (m l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation O r := (@metric_open_ball R (X m) 0 r).
Local Notation Du r u := (@current_map_differential R m l (U r) u).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation L2 r := (total_scalar_lp (mu r) (2:R)%:E).
Local Notation lp r := (finite_total_scalar_lp_norm (mu r) (2:R)%:E).
Local Notation DD r := (@distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) (U r) (hU r)).
Local Notation Act r := (@mk2_6_2_L_action R m l (U r) (hU r) (U r)).
Local Notation W r := (@mk2_6_2_vector_w1p R m l (U r) (hU r) 2).
Local Notation Diff D F := (fun x : X m => NH (D x-F x)).

Variables (g w u : X m -> X l) (D F : X m -> H) (dG : H -> Hom H R^o).
Variables (s Lambda energy : R).
Local Notation r := (32*s).
Local Notation b := (64*s).
Local Notation a := (4096*s).
Local Notation Dg := (@mk2_9_19_total_lipschitz_gradient R m l g).
Local Notation actual F := [set x : X m | has_norm_differential (N m) (N l) setT g x (F x)].
Local Notation grad := (Diff D (Du b w)).
Local Notation large := (Diff F (Du a u)).

Theorem mk2_9_24_comparison_gradient_and_action (S : DD b) :
  0 < s -> is_metric_lipschitz_bound setT g Lambda ->
  W b g D -> W a g F -> W b w (Du b w) -> W a u (Du a u) ->
  measure_almost_everywhere (mu b) (actual D) -> measure_almost_everywhere (mu a) (actual F) ->
  Act b dG F S -> is_elliptic_gradient_square (U b) (fun x => Dg x-Du a u x) energy ->
  lp b (Diff F (Du b w)) <= 3*lp b large ->
  (Act b dG Dg S /\ (lp b large)^+2 = energy /\
   0 <= lp r grad /\ 0 <= lp b large /\ lp r grad <= 3*lp b large).
Proof.
move=> s0 lips Wg Wbig Ww Wu ordinary ordinary_big equation integral estimate.
have rb : r <= b by rewrite ler_pM2r ?ler_nat.
have ba : b <= a by rewrite ler_pM2r ?ler_nat.
have hm := measure_restrict_is_measure LM (U b).
have same := @mk2_9_23_common_barycentre_gradient R m l b a g D F ba ordinary ordinary_big.
have [_ [agrees _]] := @mk2_9_19_lipschitz_gradient_data R m l g Lambda lips.
have canonical : measure_almost_everywhere (mu b) [set x : X m | F x=Dg x].
  apply: (@measure_almost_everywhere_mono R (X m) (mu b) hm _ _ _ (measure_almost_everywhere_and hm ordinary same)).
  by move=> x [dx forward]; exact: etrans (esym forward) (esym (agrees x _ dx)).
have Wb_g := @mk2_9_23_comparison_sobolev_restriction R m l b a ba 2 g F (ler1n R 2) Wbig.
have Wb_u := @mk2_9_23_comparison_sobolev_restriction R m l b a ba 2 u (Du a u) (ler1n R 2) Wu.
have Wb_can : W b g Dg.
  apply: (@mk2_7_6_sobolev_representative_agreement R m l (U b) (hU b) 2 g g F Dg _ canonical Wb_g).
  exact: (@measure_almost_everywhere_mono R (X m) (mu b) hm _ _ _ (measure_almost_everywhere_true hm)).
have grad_L : L2 b grad.
  exact: (@mk2_6_16_hom_difference_l2 R m l (U b) _ _ Wg.2.1 Ww.2.1 Wg.2.2.2.1 Ww.2.2.2.1).
have large_L : L2 b large.
  exact: (@mk2_6_16_hom_difference_l2 R m l (U b) _ _ Wb_g.2.1 Wb_u.2.1 Wb_g.2.2.2.1 Wb_u.2.2.2.1).
have canon_L : L2 b (Diff Dg (Du a u)).
  exact: (@mk2_6_16_hom_difference_l2 R m l (U b) _ _ Wb_can.2.1 Wb_u.2.1 Wb_can.2.2.2.1 Wb_u.2.2.2.1).
have match_L : L2 b (Diff F (Du b w)).
  exact: (@mk2_6_16_hom_difference_l2 R m l (U b) _ _ Wb_g.2.1 Ww.2.1 Wb_g.2.2.2.1 Ww.2.2.2.1).
have same_norm D1 D2 E0 : L2 b (Diff D1 E0) -> L2 b (Diff D2 E0) ->
    measure_almost_everywhere (mu b) [set x : X m | D1 x=D2 x] -> lp b (Diff D1 E0)=lp b (Diff D2 E0).
  move=> L1 L2 ae; rewrite /finite_total_scalar_lp_norm.
  apply: congr1; apply: (@total_scalar_lp_norm_almost_equal R (X m) (mu b) hm (2:R)%:E _ _ L1 L2).
  by apply: (@measure_almost_everywhere_mono R (X m) (mu b) hm _ _ _ ae)=> x /= ->.
have measured : measure_measurable Leb (U b).
  have equal : U b=O b by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
  rewrite equal; exact: (@borel_regular_open_measurable R (X m) Leb (@euclidean_lebesgue_borel_regular R m) _
    (@metric_open_ball_open R (X m) (0:X m) b)).
have [en0 root] := @mk2_9_24_gradient_norm_of_energy R m l (U b) (fun x => Dg x-Du a u x) energy measured canon_L integral.
have same_en := same_norm F Dg (Du a u) large_L canon_L canonical.
rewrite -(same_norm D F (Du b w) grad_L match_L same) in estimate.
have [small_L restrict] := @gt_ball_lp_restriction R m 0 2 r b grad (ler1n R 2) rb grad_L.
have small0 : 0 <= lp r grad.
  exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (measure_restrict_is_measure LM (U r)) (2:R)%:E) small_L).
split; first exact (@mk2_7_6_stationary_representative_agreement R m l (U b) (hU b) dG F Dg S measured canonical equation).
rewrite same_en; split=> //; split=> //; split=> //.
by rewrite -same_en; exact: le_trans restrict estimate.
Qed.

End DecayHeightGradientAtScales.
