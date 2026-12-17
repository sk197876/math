(** Federer (1969), 4.2.28, pp. 433–434. Analytic chains
    are determined locally by their current germs. This
    is used for the time-zero restriction in 4.3.18, p. 459. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportLinearUnion
  FlatChainLocalisationOpen IntegralCurrentClassesUP AnalyticSetLocalDepth
  AnalyticChainUP AnalyticChainGroup.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainGermTransfer.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation spt m := (@current_support R h2 n U hU m).
Local Notation bd m := (@current_boundary R h2 n m U hU).
Local Notation depth A a := (@analytic_set_local_depth R n A a).
Local Notation Ana m := (@is_analytic_chain R h2 n U hU m).

(** Source for [analytic_chain_germ_support_depth]: the
    support dimensions of Federer 4.2.28, p. 433, depend
    only on a neighbourhood of the point in 3.4.5, p. 319. *)
Local Lemma analytic_chain_germ_support_depth m (T P : C m) a :
  spt m T a -> ~ spt m (T-P) a ->
  spt m P a /\ (depth (spt m T) a <= depth (spt m P) a)%N.
Proof.
move=> ha hOff.
have hSub : spt m T `<=` spt m (T-P) `|` spt m P.
  have h := @current_support_linear_union R h2 n m U hU 1 (T-P) P.
  by rewrite scale1r subrK in h.
have [r [hr hR]] := @flat_chain_localisation_open_ball_complement R h2 n U hU m
  (T-P) a ha.1 hOff.
split.
  by move: (hSub a ha)=> [hx|//]; exfalso; exact: hOff hx.
apply: (@analytic_chain_local_depth_local R n (spt m T) (spt m P) a r hr)=> x hx hX.
by move: (hSub x hx)=> [h|//]; exfalso; exact: hR x hX h.
Qed.

(** Source for [analytic_chain_germ_transfer]: each dimension
    and the locally integral-flat germ condition in Federer
    4.2.28, p. 433, transfer from a current agreeing near the point. *)
Theorem analytic_chain_germ_transfer m (T : C m) :
  (forall a, U a -> exists P : C m, Ana m P /\ ~ spt m (T-P) a) -> Ana m T.
Proof.
move=> hLocal; split.
- move=> a ha.
  have [P [[hP _ _] hOff]] := hLocal a ha.
  have [Q [hQ hPQ]] := hP a ha.
  exists Q; split=> //.
  have h := @current_support_linear_union R h2 n m U hU 1 (T-P) (P-Q).
  rewrite scale1r addrA subrK in h.
  by move=> hx; case: (h a hx); [exact: hOff | exact: hPQ].
- move=> a ha.
  have [P [[_ hP _] hOff]] := hLocal a ha.1.
  have [hPa hD] := analytic_chain_germ_support_depth ha hOff.
  exact: leq_trans hD (hP a hPa).
- case: m T hLocal=> [|j] T hLocal //= a ha.
  have [P [[_ _ hP] hOff]] := hLocal a ha.1.
  have hB : ~ spt j (bd j T-bd j P) a.
    rewrite -(linearB (hom_as_linear (bd j))).
    move=> h; exact: hOff (@current_boundary_support_subset R h2 n j U hU (T-P) a h).
  have [hPa hD] := analytic_chain_germ_support_depth ha hB.
  exact: leq_trans hD (hP a hPa).
Qed.
End AnalyticChainGermTransfer.
