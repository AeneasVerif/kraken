module

public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.PropSearch.WpOvfFlush
import LeanQbe.T.Examples.Kissat.Proof.PropSearch.WpOvfTail
import LeanQbe.T.Examples.Kissat.Proof.PropSearch.WpProp

namespace LeanQbe.T.Examples.Kissat.Proof.PropSearch

open LeanQbe.T

public theorem cert :
    SegCert Spec.deps LeanQbe.T.Examples.Kissat.Src.PropSearch.fns Spec.specs := by
  intro Γ hdeps hrows
  have hWatchPush := Spec.deps_has_kissat_push_watch hdeps
  have hWm4 := Spec.deps_has_kissat_get_watermark4 hdeps
  have hAddTicks := Spec.deps_has_kissat_add_ticks hdeps
  have hBt := Spec.deps_has_kissat_backtrack hdeps
  have hOvf := Spec.has_kissat_propagate_watch_overflow hrows
  have hFlushSlow := Spec.has_kissat_flush_delayed_slow hrows
  have hFlushDel := Spec.has_kissat_flush_delayed_watches hrows
  have hIgnHot := Spec.has_kissat_propagate_ignore_hot hrows
  have hProp := Spec.has_kissat_search_propagate hrows
  exact ⟨SpecEntry.Impl.of (kissat_propagate_watch_overflow_wp Γ hWatchPush),
    ⟨SpecEntry.Impl.of (kissat_flush_delayed_slow_wp Γ hWatchPush),
      ⟨SpecEntry.Impl.of (kissat_flush_delayed_watches_wp Γ hFlushSlow),
        ⟨SpecEntry.Impl.of
            (kissat_propagate_ignore_hot_wp Γ hOvf hFlushDel hFlushSlow hWm4 hAddTicks),
          ⟨SpecEntry.Impl.of (kissat_propagate_ignore_wp Γ hOvf hFlushDel hFlushSlow hWm4
              hAddTicks),
            ⟨SpecEntry.Impl.of
                (kissat_search_propagate_wp Γ hOvf hFlushDel hFlushSlow hWm4 hAddTicks hIgnHot),
              ⟨SpecEntry.Impl.of (kissat_flush_trail_wp Γ hBt hProp),
                ⟨SpecEntry.Impl.of
                    (kissat_propagate_beyond_conflicts_wp Γ hOvf hFlushDel hFlushSlow hWm4
                      hAddTicks),
                  trivial⟩⟩⟩⟩⟩⟩⟩⟩

end LeanQbe.T.Examples.Kissat.Proof.PropSearch
