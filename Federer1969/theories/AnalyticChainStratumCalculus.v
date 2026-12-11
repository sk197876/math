(** Federer (1969), 4.2.28, p. 434. The original stratification
    components retain functional analytic presentations after
    translating the centre and removing the exceptional varieties. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  NormAnalyticUP AnalyticSourceTranslation FunctionalAnalyticSubmanifoldUP
  NormBoundedLinearTopology
  FiniteAnalyticVarietyUP FiniteAnalyticVarietyLaws
  FiniteAnalyticVarietyBoundary
  AnalyticChainOrientationField AnalyticChainBlockTranslation
  AnalyticChainBlockCutGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainStratumCalculus.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation shift := (@analytic_block_translate_set R n).
Local Notation variety := (@is_finite_analytic_variety R X NX hNX).

(** Source for [analytic_chain_stratum_translate_differential]:
    actual defining differentials are transported when the
    centre is translated to zero, Federer 4.2.28, p. 434. *)
Lemma analytic_chain_stratum_translate_differential (U : set X)
    (f : X -> R) (a x : X) (L : Hom X R^o) :
  has_norm_differential NX NS U f (a + x) L ->
  has_norm_differential NX NS (shift a U) (fun y => f (a + y)) x L.
Proof.
move=> [hInterior hBound hRem]; constructor; try exact hBound.
- have [r [hr hBall]] := hInterior.
  exists r; split=> // v hv.
  change (U (a + (x + v))).
  rewrite addrA; exact: hBall v hv.
move=> e he.
have [r [hr hBall]] := hRem e he.
exists r; split=> // v hPt hv.
change (U (a + (x + v))) in hPt.
rewrite addrA in hPt *.
exact: hBall v hPt hv.
Qed.

(** Source for [analytic_chain_stratum_translate_presentation]:
    the functional analytic strata used at zero in Federer
    4.2.28, p. 434 transport to their original centres with the
    same defining equations composed with the translation. *)
Lemma analytic_chain_stratum_translate_presentation m (U S : set X)
    (f : 'I_(n - m) -> X -> R) (g : X -> R) (a : X) :
  @is_functional_analytic_presentation R n m U S f g ->
  @is_functional_analytic_presentation R n m (shift a U) (shift a S)
    (fun i x => f i (a + x)) (fun x => g (a + x)).
Proof.
move=> [hmn [hU [hF [hG [hEq hDiff]]]]].
split; first exact hmn.
split; first exact: analytic_block_translate_open hU.
split.
  move=> i; exact: (@norm_analytic_source_translation R X R^o NX NS hNX hNS
    U (f i) a (hF i)).
split.
  exact: (@norm_analytic_source_translation R X R^o NX NS hNX hNS U g a hG).
split; first by move=> x; exact: hEq (a + x).
move=> x hx.
have [D [hD hI]] := hDiff (a + x) hx.
exists D; split; last exact hI.
move=> i; exact: analytic_chain_stratum_translate_differential (hD i).
Qed.

(** Source for [analytic_chain_stratum_translate_closure]: the
    relative closures of the strata used in Federer 4.2.28,
    p. 434 are carried by the actual translation. *)
Lemma analytic_chain_stratum_translate_closure (S : set X) (a : X) :
  shift a (@closure XT S) = @closure XT (shift a S).
Proof.
apply/seteqP; split; first exact: analytic_block_translate_closure_subset.
move=> x hx.
have e : shift (-a) (shift a S) = S.
  apply: funext=> y.
  change (S (a + (-a + y)) = S y).
  by rewrite addrA addrN add0r.
have h : shift (-a) (@closure XT (shift a S)) (a + x).
  change (@closure XT (shift a S) (-a + (a + x))).
  by rewrite addrA addNr add0r.
have hCl := @analytic_block_translate_closure_subset R n (-a) (shift a S)
  (a + x) h.
by rewrite e in hCl.
Qed.

(** Source for [analytic_chain_stratum_variety_finite_union]:
    the union of the finitely many exceptional analytic
    varieties of 3.4.8(11) used in Federer 4.2.28, p. 434. *)
Lemma analytic_chain_stratum_variety_finite_union (U : set X) (I : finType)
    (G : I -> set X) :
  @open XT U -> (forall i, variety U (G i)) -> variety U (\bigcup_i G i).
Proof.
move=> hU hG.
have eI : @setT I = [set` enum I].
  apply/seteqP; split=> i _; last exact Logic.I.
  by change (is_true (i \in enum I)); rewrite mem_enum.
rewrite eI bigcup_seq.
elim: (enum I) => [|i L ih].
- rewrite big_nil.
  exact: (@finite_analytic_variety_domain_empty R X NX hNX U hU).
rewrite big_cons; exact: finite_analytic_variety_union (hG i) ih.
Qed.

(** Source for [analytic_chain_stratum_remove_variety]: the
    supplemental correction to Federer 4.2.28, p. 434 removes
    the later G_j from S_i before taking components. A single
    analytic cutoff implements removal of their finite union. *)
Lemma analytic_chain_stratum_remove_variety m (U S G : set X)
    (f : 'I_(n - m) -> X -> R) (g : X -> R) :
  @is_functional_analytic_presentation R n m U S f g -> variety U G ->
  exists h : X -> R,
    @is_functional_analytic_presentation R n m U (S `\` G) f
      (fun x => g x * h x).
Proof.
move=> hP hG.
have [h [hH hEq]] := finite_analytic_variety_one_equation hG.
exists h.
have e : S `\` G = [set x | S x /\ h x <> 0].
  apply/seteqP; split=> x.
  - move=> [hx hn]; split; first exact hx.
    move=> hZero; apply: hn; apply/hEq.
    exact: conj ((hP.2.2.2.2.1 x).1 hx).1 hZero.
  move=> [hx hn]; split; first exact hx.
  move=> /hEq [_ hZero]; exact: hn hZero.
rewrite e; exact: analytic_block_presentation_nonzero_cut hP hH.
Qed.
End AnalyticChainStratumCalculus.
