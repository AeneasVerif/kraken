module

public import LeanQbe.T.Examples.Quartz.X4ProRetrofit.BoardNetlistDataCore
public import LeanQbe.T.Examples.Quartz.X4ProRetrofit.BoardNetlistDataRevC
public import LeanQbe.T.Examples.Quartz.X4ProRetrofit.BoardNetlistDataBao1x
public import LeanQbe.T.Examples.Quartz.X4ProRetrofit.BoardNetlistDataTt27a

set_option autoImplicit false

namespace BoardNetlistData

@[expose] public section

def hasBoardTt27aC5 : Bool := true
def allBoards : List BoardNetlist := [boardRevCDual, boardBao1xC5, boardTt27aC5]


end

end BoardNetlistData
