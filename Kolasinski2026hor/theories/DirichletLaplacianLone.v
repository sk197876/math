(** MK2, Remark 6.12, p. 19. The constant Laplace form has
    scaled Lipschitz bound zero in Lemma 6.11. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormTopologyAdapters InnerProductUP HilbertFormCompactness RealNormUP NormDifferentialUP
  Distributions SymmetricForms SymmetricOperatorNorm MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic TotalScalarLpFiniteSeminorm.
From MK2 Require Import VectorSobolevTrace NegativeNorms EllipticOperators Ellipticity.
From MK2 Require Import DirichletLoneEstimate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletLaplacianLone.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation U a r := [set x : E | NX (x-a)<r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation DD W hW := (@distribution_space R X Y NX NY GX GY W hW).
Local Notation Neg W hW := (@mk2_6_6_negative_norm R m k W hW 0 +oo).

Theorem mk2_6_12_laplacian_lone_estimate :
  exists Gamma, 0 < Gamma /\
  forall (a : X) (r : R) (hU : forall x, U a r x -> norm_domain_interior NX (U a r) x)
    u F (S : DD (U a r) hU),
    0 < r ->
    @mk2_6_16_vector_w1p_zero_trace R m k (U a r) hU 1 u F ->
    @mk2_6_2_T_action R m k (U a r) hU setT (fun _ => b0) F S ->
    ((finite_total_scalar_lp_norm (mu (U a r)) 1%:E (fun x => NY (u x)))%:E <=
      (Gamma*r)%:E * Neg (U a r) hU S)%E.
Proof.
have [eps [heps hGamma]] := @mk2_6_11_lone_estimate R n k.
have [Gamma [hGamma0 hEst]] := hGamma 0 (lexx _).
exists Gamma; split=> // a r hU u F S hr hu hS.
have hZero : (op (0%R : A) <= 0)%E.
  apply: symmetric_operator_norm_least=> t _.
  by rewrite sform_zeroE normr0 lexx.
have hNear : measure_almost_everywhere (mu (U a r))
    [set x : E | (op (b0-b0)%R <= eps%:E)%E].
  apply: (@measure_almost_everywhere_mono R E _ (hm (U a r)) setT _ _ (measure_almost_everywhere_true (hm (U a r))))=> x _.
  change (op (b0-b0)%R <= eps%:E)%E.
  rewrite subrr; apply: le_trans hZero _.
  by rewrite lee_fin; exact: ltW (andP heps).1.
have hLip x y : U a r x -> U a r y -> (op (b0-b0)%R <= (0*NX (x-y))%:E)%E.
  by move=> _ _; rewrite subrr mul0r.
exact: (@hEst a r hU (fun _ => b0) u F S 0 hr (lexx _) ltac:(by rewrite mulr0 lexx) hu hS hNear hLip).
Qed.
End DirichletLaplacianLone.
