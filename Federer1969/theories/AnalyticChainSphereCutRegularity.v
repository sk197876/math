(** Federer (1969), 4.2.28, p. 434. The analytic function
    selecting an original open ball is continuous on the
    whole space and analytic on every open domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  RealMetricBackground NormAnalyticUP NormAnalyticConstant NormAnalyticLocal
  NormAnalyticOperations NormRegularity NormClassZeroTopology
  EuclideanSquaredNormAnalytic AnalyticSourceTranslation
  ScalarNormExtendedEmbedding AnalyticChainLocalBallBlocks.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticSphereCut.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Analytic := (@norm_analytic R X R^o NX NS hNX hNS).
Variable a : X.
Variable r : R.
Local Notation u := (@analytic_chain_sphere_cut R n a r).

(** Source for [analytic_chain_sphere_cut_analytic]: the
    sphere function used in the compact block cut in
    Federer 4.2.28, p. 434 is the actual squared norm
    polynomial translated to the centre of the ball. *)
Theorem analytic_chain_sphere_cut_analytic (W : set X) :
  (forall x, W x -> norm_domain_interior NX W x) -> Analytic W u.
Proof.
move=> hW.
have hSquare0 := @norm_analytic_source_translation R X R^o NX NS hNX hNS
  (@setT X) (fun x => (NX x)^+2) (-a) (@euclidean_squared_norm_analytic R n).
have hSquare : Analytic W (fun x => (NX (x-a))^+2).
  have e : (fun x => (NX (x-a))^+2) = (fun x => (NX (-a+x))^+2).
    by apply: funext=> x; rewrite addrC.
  rewrite e; apply: (@norm_analytic_open_restriction R X R^o NX NS hNX hNS
    [set x | @setT X (-a + x)] W _ (fun _ _ => Logic.I) hW hSquare0).
have hConst := @norm_constant_analytic R X R^o NX NS hNX hNS W hW (r^+2).
exact: norm_analytic_subtract hConst hSquare.
Qed.

(** Source for [analytic_chain_sphere_cut_continuous]: use
    the same sphere function in the continuous-superlevel
    approximation of the ball cut in Federer 4.2.28, p. 434. *)
Theorem analytic_chain_sphere_cut_continuous :
  continuous (u : XT -> real_line_metric R).
Proof.
have hWhole x : @setT X x -> norm_domain_interior NX setT x.
  by move=> _; exists 1; split=> //; exact: ltr01.
have hAna := @analytic_chain_sphere_cut_analytic setT hWhole.
have hClass := norm_class_continuous (norm_analytic_class_all_orders hAna 0%N).
pose RT := real_norm_metric_space hNS.
have hC : continuous (fun x : XT => (u x : RT)).
  move=> x.
  exact: (@norm_class_zero_continuous_at R X R^o NX NS hNX hNS
    setT u x hClass Logic.I).
move=> x.
exact: (@continuous_comp XT RT (real_line_metric R)
  (fun x : XT => (u x : RT)) (fun t : RT => (t : real_line_metric R)) x
  (hC x) (@scalar_norm_real_identity_continuous R (u x))).
Qed.
End AnalyticSphereCut.
